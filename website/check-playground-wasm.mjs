#!/usr/bin/env node
// Pin the built Wasm playground module against
// website/playground.json: every shipped example, run
// through the exact JS/WASI shim the browser uses
// (website/wasi-shim.js), must produce the pre-generated
// TLA+, check text, exit code, and explored-state count.
// One edited model is checked too, so the pin covers the
// live path (a verdict no pre-generated entry carries),
// not just replaying the examples.
//
// Usage: node website/check-playground-wasm.mjs [WASM_PATH]
//        (default website/wasm/tla-playground.wasm, built
//        by website/build-playground-wasm.sh)
// Exit 0 when every case matches, 1 otherwise. Runs in
// CI's wasm job and in the Pages workflow before deploy.

import { readFile } from "node:fs/promises";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const wasmPath = process.argv[2]
  || join(here, "wasm", "tla-playground.wasm");
const { runWasiModule } = createRequire(import.meta.url)(
  join(here, "wasi-shim.js"));

const playground = JSON.parse(
  await readFile(join(here, "playground.json"), "utf8"));
const module = await WebAssembly.compile(await readFile(wasmPath));

let failures = 0;
function expect(label, condition, detail) {
  if (condition) {
    console.log(`ok: ${label}`);
  } else {
    failures += 1;
    console.error(`FAIL: ${label}\n${detail}`);
  }
}

async function runCase(fileName, source) {
  return runWasiModule(module, {
    args: ["tla-wasm", fileName],
    stdin: source
  });
}

for (const entry of playground.examples) {
  const result = await runCase(entry.file, entry.source);
  const marker = "\n====\n";
  const split = result.stdout.indexOf(marker);
  const tla = split >= 0
    ? result.stdout.slice(0, split + marker.length) : "";
  const check = split >= 0
    ? result.stdout.slice(split + marker.length).trim() : "";
  const explored = /explored (\d+) states/.exec(check);
  expect(
    `${entry.file}: verdict matches playground.json`,
    result.exitCode === entry.exitCode
      && tla === entry.tla
      && check === entry.check
      && explored !== null
      && Number(explored[1]) === entry.exploredStates,
    `exit ${result.exitCode} (want ${entry.exitCode})\n`
      + `stdout:\n${result.stdout}\nstderr:\n${result.stderr}`);
}

// The counter with its bound edited from 3 to 5: no
// pre-generated entry has this verdict (violation at
// count = 5, 6 states explored), so matching it proves
// the module really checks the source it is given.
const counter = playground.examples.find(
  (entry) => entry.file === "counter.swift");
const edited = counter.source.replace("count < 3", "count < 5");
const editedResult = await runCase("model.tla.swift", edited);
expect(
  "edited counter (count < 5): live verdict",
  editedResult.exitCode === 1
    && editedResult.stdout.includes("---- MODULE Model ----")
    && editedResult.stdout.includes(
      'Check: invariant "small" violated (explored 6 states)')
    && editedResult.stdout.includes("increment: count = 5"),
  `exit ${editedResult.exitCode}\nstdout:\n${editedResult.stdout}`
    + `\nstderr:\n${editedResult.stderr}`);

// A model that does not parse: exit 2, error on stderr,
// nothing on stdout (the page shows the error and keeps
// the previous result marked stale).
const brokenResult = await runCase(
  "model.tla.swift", "var count = \n");
expect(
  "unparseable model: exit 2 with stderr",
  brokenResult.exitCode === 2
    && brokenResult.stdout === ""
    && brokenResult.stderr.startsWith("error: model.tla.swift:"),
  `exit ${brokenResult.exitCode}\nstdout:\n${brokenResult.stdout}`
    + `\nstderr:\n${brokenResult.stderr}`);

if (failures > 0) {
  console.error(`${failures} playground wasm case(s) failed`);
  process.exit(1);
}
console.log(
  `playground wasm: ${playground.examples.length} examples`
  + " + edited + unparseable cases match");
