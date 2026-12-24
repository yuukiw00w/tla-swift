// The playground's Web Worker: runs the Wasm checker
// (tla-playground.wasm, built by
// website/build-playground-wasm.sh) off the main thread
// behind website/wasi-shim.js, so a model that explores
// its full 10,000-state bound never freezes the page.
// The compiled module is cached across runs; each run is
// a fresh instance with the edited source on stdin, in
// the Sources/tla-wasm protocol (argv[1] = file name).
//
// Message in:  {id, fileName, source}
// Message out: {id, ok: true, exitCode, stdout, stderr}
//              {id, ok: false, error}  (module missing or
//              trapped; the page keeps the pre-generated
//              result and says so)
"use strict";

importScripts("wasi-shim.js");

var modulePromise = null;

function loadModule() {
  if (!modulePromise) {
    modulePromise = fetch("tla-playground.wasm")
      .then(function (response) {
        if (!response.ok) {
          throw new Error(
            "tla-playground.wasm: HTTP " + response.status);
        }
        return response.arrayBuffer();
      })
      .then(function (bytes) {
        return WebAssembly.compile(bytes);
      })
      .catch(function (error) {
        modulePromise = null; // a later run may retry
        throw error;
      });
  }
  return modulePromise;
}

self.onmessage = function (event) {
  var request = event.data;
  loadModule()
    .then(function (module) {
      return TLAWasi.runWasiModule(module, {
        args: ["tla-wasm", request.fileName],
        stdin: request.source
      });
    })
    .then(function (result) {
      self.postMessage({
        id: request.id,
        ok: true,
        exitCode: result.exitCode,
        stdout: result.stdout,
        stderr: result.stderr
      });
    })
    .catch(function (error) {
      self.postMessage({
        id: request.id,
        ok: false,
        error: String(error && error.message || error)
      });
    });
};
