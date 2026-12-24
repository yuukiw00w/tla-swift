// A minimal WASI preview1 host for the playground checker
// (Sources/tla-wasm), dependency-free so the static site
// stays dependency-free. The module is a stdin/stdout
// filter -- model source in, generated TLA+ and verdict
// out -- so the shim only has to be honest about args,
// stdin, stdout/stderr, clocks, and randomness; every
// filesystem and socket call reports the errno a host
// with no preopened directories would (BADF/NOENT/NOSYS),
// which is the same surface Node's WASI host gives it
// with no preopens. website/check-playground-wasm.mjs
// runs the built module through this exact shim under
// Node and pins its verdicts against playground.json, so
// what CI verifies is what the browser runs; only the
// browser itself is outside that pin.
//
// Loaded two ways: importScripts in
// website/playground-worker.js (global TLAWasi), and
// require() from the Node harness (module.exports).
(function (global) {
  "use strict";

  var ERRNO = {
    SUCCESS: 0, BADF: 8, INVAL: 28, IO: 29, NOENT: 44,
    NOSYS: 52, NOTCAPABLE: 76, SPIPE: 70
  };
  var FILETYPE_CHARACTER_DEVICE = 2;

  function WasiExit(code) {
    this.code = code;
  }

  // Run one instantiation. `module` is a compiled
  // WebAssembly.Module (the worker caches it; each run is
  // a fresh instance, so no checker state leaks between
  // models). Resolves {exitCode, stdout, stderr}; rejects
  // on a trap, with the captured stderr in the message.
  function runWasiModule(module, options) {
    var args = (options && options.args) || ["tla-wasm"];
    var stdin = new TextEncoder().encode(
      (options && options.stdin) || "");
    var stdinOffset = 0;
    var stdoutChunks = [];
    var stderrChunks = [];
    var instance = null;

    function memory() { return instance.exports.memory; }
    function view() { return new DataView(memory().buffer); }
    function bytes() { return new Uint8Array(memory().buffer); }

    function writeStringList(list, ptrsPtr, bufPtr) {
      var v = view(), b = bytes(), offset = bufPtr;
      list.forEach(function (text, i) {
        var encoded = new TextEncoder().encode(text);
        v.setUint32(ptrsPtr + i * 4, offset, true);
        b.set(encoded, offset);
        offset += encoded.length;
        b[offset] = 0;
        offset += 1;
      });
    }
    function stringListSizes(list, countPtr, sizePtr) {
      var v = view();
      var size = list.reduce(function (total, text) {
        return total + new TextEncoder().encode(text).length + 1;
      }, 0);
      v.setUint32(countPtr, list.length, true);
      v.setUint32(sizePtr, size, true);
      return ERRNO.SUCCESS;
    }
    function readIovecs(iovsPtr, iovsLen) {
      var v = view(), iovecs = [];
      for (var i = 0; i < iovsLen; i++) {
        iovecs.push({
          ptr: v.getUint32(iovsPtr + i * 8, true),
          len: v.getUint32(iovsPtr + i * 8 + 4, true)
        });
      }
      return iovecs;
    }

    var wasi = {
      args_get: function (argvPtr, argvBufPtr) {
        writeStringList(args, argvPtr, argvBufPtr);
        return ERRNO.SUCCESS;
      },
      args_sizes_get: function (argcPtr, argvBufSizePtr) {
        return stringListSizes(args, argcPtr, argvBufSizePtr);
      },
      environ_get: function () { return ERRNO.SUCCESS; },
      environ_sizes_get: function (countPtr, sizePtr) {
        return stringListSizes([], countPtr, sizePtr);
      },

      fd_close: function (fd) {
        return fd <= 2 ? ERRNO.SUCCESS : ERRNO.BADF;
      },
      fd_fdstat_get: function (fd, bufPtr) {
        if (fd > 2) return ERRNO.BADF;
        var v = view();
        v.setUint8(bufPtr, FILETYPE_CHARACTER_DEVICE);
        v.setUint16(bufPtr + 2, 0, true); // fs_flags
        v.setBigUint64(bufPtr + 8, 0xffffffffffffffffn, true);
        v.setBigUint64(bufPtr + 16, 0xffffffffffffffffn, true);
        return ERRNO.SUCCESS;
      },
      fd_fdstat_set_flags: function (fd) {
        return fd <= 2 ? ERRNO.SUCCESS : ERRNO.BADF;
      },
      fd_fdstat_set_rights: function (fd) {
        return fd <= 2 ? ERRNO.SUCCESS : ERRNO.BADF;
      },
      fd_filestat_get: function (fd, bufPtr) {
        if (fd > 2) return ERRNO.BADF;
        bytes().fill(0, bufPtr, bufPtr + 64);
        view().setUint8(bufPtr + 16, FILETYPE_CHARACTER_DEVICE);
        return ERRNO.SUCCESS;
      },
      fd_filestat_set_size: function () { return ERRNO.NOSYS; },
      fd_filestat_set_times: function () { return ERRNO.SUCCESS; },
      fd_prestat_get: function () { return ERRNO.BADF; },
      fd_prestat_dir_name: function () { return ERRNO.BADF; },
      fd_read: function (fd, iovsPtr, iovsLen, nreadPtr) {
        if (fd !== 0) return ERRNO.BADF;
        var b = bytes(), total = 0;
        readIovecs(iovsPtr, iovsLen).forEach(function (iovec) {
          var available = Math.min(
            iovec.len, stdin.length - stdinOffset);
          if (available <= 0) return;
          b.set(
            stdin.subarray(stdinOffset, stdinOffset + available),
            iovec.ptr);
          stdinOffset += available;
          total += available;
        });
        view().setUint32(nreadPtr, total, true);
        return ERRNO.SUCCESS;
      },
      fd_pread: function () { return ERRNO.NOSYS; },
      fd_write: function (fd, iovsPtr, iovsLen, nwrittenPtr) {
        if (fd !== 1 && fd !== 2) return ERRNO.BADF;
        var b = bytes(), total = 0;
        var chunks = fd === 1 ? stdoutChunks : stderrChunks;
        readIovecs(iovsPtr, iovsLen).forEach(function (iovec) {
          chunks.push(b.slice(iovec.ptr, iovec.ptr + iovec.len));
          total += iovec.len;
        });
        view().setUint32(nwrittenPtr, total, true);
        return ERRNO.SUCCESS;
      },
      fd_pwrite: function () { return ERRNO.NOSYS; },
      fd_readdir: function () { return ERRNO.BADF; },
      fd_renumber: function () { return ERRNO.NOSYS; },
      fd_seek: function () { return ERRNO.SPIPE; },
      fd_tell: function () { return ERRNO.SPIPE; },
      fd_advise: function () { return ERRNO.SUCCESS; },
      fd_allocate: function () { return ERRNO.NOSYS; },
      fd_datasync: function () { return ERRNO.SUCCESS; },
      fd_sync: function () { return ERRNO.SUCCESS; },

      path_create_directory: function () { return ERRNO.NOSYS; },
      path_filestat_get: function () { return ERRNO.NOENT; },
      path_filestat_set_times: function () { return ERRNO.NOENT; },
      path_link: function () { return ERRNO.NOSYS; },
      path_open: function () { return ERRNO.NOENT; },
      path_readlink: function () { return ERRNO.NOENT; },
      path_remove_directory: function () { return ERRNO.NOSYS; },
      path_rename: function () { return ERRNO.NOSYS; },
      path_symlink: function () { return ERRNO.NOSYS; },
      path_unlink_file: function () { return ERRNO.NOSYS; },

      poll_oneoff: function (inPtr, outPtr, nsubscriptions, neventsPtr) {
        // No event source can fire in this host (stdin is a
        // fixed buffer, already readable). Report every
        // subscription as ready so a poller proceeds to the
        // read it was waiting on instead of spinning.
        var v = view();
        for (var i = 0; i < nsubscriptions; i++) {
          var userdata = v.getBigUint64(inPtr + i * 48, true);
          var type = v.getUint8(inPtr + i * 48 + 8);
          v.setBigUint64(outPtr + i * 32, userdata, true);
          v.setUint16(outPtr + i * 32 + 8, ERRNO.SUCCESS, true);
          v.setUint8(outPtr + i * 32 + 10, type);
        }
        v.setUint32(neventsPtr, nsubscriptions, true);
        return ERRNO.SUCCESS;
      },
      proc_exit: function (code) { throw new WasiExit(code); },
      proc_raise: function () { return ERRNO.NOSYS; },
      sched_yield: function () { return ERRNO.SUCCESS; },

      clock_res_get: function (id, resultPtr) {
        view().setBigUint64(resultPtr, 1000n, true);
        return ERRNO.SUCCESS;
      },
      clock_time_get: function (id, precision, resultPtr) {
        var ns = id === 0
          ? BigInt(Date.now()) * 1000000n
          : BigInt(Math.round(performance.now() * 1000000));
        view().setBigUint64(resultPtr, ns, true);
        return ERRNO.SUCCESS;
      },
      random_get: function (bufPtr, bufLen) {
        var b = bytes();
        for (var offset = 0; offset < bufLen; offset += 65536) {
          crypto.getRandomValues(b.subarray(
            bufPtr + offset,
            bufPtr + Math.min(offset + 65536, bufLen)));
        }
        return ERRNO.SUCCESS;
      },

      sock_accept: function () { return ERRNO.NOSYS; },
      sock_recv: function () { return ERRNO.NOSYS; },
      sock_send: function () { return ERRNO.NOSYS; },
      sock_shutdown: function () { return ERRNO.NOSYS; }
    };

    function decode(chunks) {
      var total = chunks.reduce(function (n, c) { return n + c.length; }, 0);
      var all = new Uint8Array(total), offset = 0;
      chunks.forEach(function (chunk) {
        all.set(chunk, offset);
        offset += chunk.length;
      });
      return new TextDecoder().decode(all);
    }

    return WebAssembly.instantiate(module, {
      wasi_snapshot_preview1: wasi
    }).then(function (created) {
      instance = created;
      var exitCode = 0;
      try {
        instance.exports._start();
      } catch (error) {
        if (error instanceof WasiExit) {
          exitCode = error.code;
        } else {
          throw new Error(
            "wasm trap: " + (error && error.message || error)
            + (stderrChunks.length
              ? "\nstderr: " + decode(stderrChunks) : ""));
        }
      }
      return {
        exitCode: exitCode,
        stdout: decode(stdoutChunks),
        stderr: decode(stderrChunks)
      };
    });
  }

  var api = { runWasiModule: runWasiModule };
  global.TLAWasi = api;
  if (typeof module !== "undefined" && module.exports) {
    module.exports = api;
  }
})(typeof self !== "undefined" ? self : globalThis);
