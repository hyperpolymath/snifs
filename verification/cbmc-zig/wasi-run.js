// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
// Minimal WASI runner for `zig test -target wasm32-wasi` binaries: node wasi-run.js <file.wasm>
// Exit status is the test binary's (non-zero if any test failed).
const { WASI } = require('node:wasi');
const fs = require('node:fs');
const wasi = new WASI({ version: 'preview1', args: ['test'], returnOnExit: true });
WebAssembly.instantiate(fs.readFileSync(process.argv[2]), wasi.getImportObject()).then(({ instance }) => {
  process.exit(wasi.start(instance));
});
