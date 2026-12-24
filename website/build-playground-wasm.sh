#!/bin/sh
# Build the playground checker for the browser:
# Sources/tla-wasm (Foundation-free, stdin/stdout) compiled
# to wasm32-unknown-wasip1 with the official Swift Wasm SDK,
# copied to website/wasm/tla-playground.wasm (gitignored;
# website/build_site.py copies it into dist/ when present,
# and the page falls back to the pre-generated results when
# it is absent).
#
# The SDK must match the toolchain exactly. Pinned here to
# Swift 6.4.3; override with TLA_WASM_SDK_ID /
# TLA_WASM_SDK_URL / TLA_WASM_SDK_CHECKSUM when the
# toolchain moves, or point TLA_WASM_SDK_BUNDLE at a local
# artifact bundle tarball to install without downloading.
#
# Usage: sh website/build-playground-wasm.sh
set -eu

cd "$(dirname "$0")/.."

SDK_ID="${TLA_WASM_SDK_ID:-swift-6.4.3-RELEASE_wasm}"
SDK_URL="${TLA_WASM_SDK_URL:-https://download.swift.org/swift-6.4.3-release/wasm-sdk/swift-6.4.3-RELEASE/swift-6.4.3-RELEASE_wasm.artifactbundle.tar.gz}"
SDK_CHECKSUM="${TLA_WASM_SDK_CHECKSUM:-5f24408dc9737ce4cb23b7e3ed4306cabfa02cc02f22ab260b14579b955d4b12}"

if ! swift sdk list | grep -qx "$SDK_ID"; then
    if [ -n "${TLA_WASM_SDK_BUNDLE:-}" ]; then
        echo "installing $SDK_ID from $TLA_WASM_SDK_BUNDLE"
        swift sdk install "$TLA_WASM_SDK_BUNDLE"
    else
        echo "installing $SDK_ID from $SDK_URL"
        swift sdk install "$SDK_URL" --checksum "$SDK_CHECKSUM"
    fi
fi

# -Osize/--strip-all keep the module in low single-digit MB
# gzipped (slice 88); the 8 MiB linker stack is what the
# recursive rewrite/evaluate paths need (slice 86: debug
# frames overflow the default JS call stack, release fits).
swift build \
    --swift-sdk "$SDK_ID" \
    -c release \
    --product tla-wasm \
    -Xswiftc -Osize \
    -Xlinker --strip-all \
    -Xlinker -z -Xlinker stack-size=8388608

BIN_PATH="$(swift build --swift-sdk "$SDK_ID" -c release \
    --show-bin-path)"
mkdir -p website/wasm
cp "$BIN_PATH/tla-wasm.wasm" website/wasm/tla-playground.wasm

bytes="$(wc -c < website/wasm/tla-playground.wasm | tr -d ' ')"
gzipped="$(gzip -9 -c website/wasm/tla-playground.wasm | wc -c | tr -d ' ')"
echo "website/wasm/tla-playground.wasm: $bytes bytes, $gzipped gzipped"
