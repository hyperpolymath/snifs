// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
// Minimal WASI runner for `zig test -target wasm32-wasi` binaries.
// usage: (cd <dir containing t.wasm> && node wasi-run.js)
// It takes no arguments: it runs `t.wasm` in the current directory (the name
// exhaustive.sh gives the test binary), so no caller-supplied path is opened.
// Exit status is the test binary's (non-zero if any test failed).
const { WASI } = require('node:wasi');
const fs = require('node:fs');
const path = require('node:path');

const WASM_NAME = 't.wasm';
const target = path.join(process.cwd(), WASM_NAME);
if (!fs.statSync(target, { throwIfNoEntry: false })?.isFile()) {
  console.error(`wasi-run: no ${WASM_NAME} in the current directory`);
  process.exit(2);
}

const wasi = new WASI({ version: 'preview1', args: ['test'], returnOnExit: true });
WebAssembly.instantiate(fs.readFileSync(target), wasi.getImportObject())
  .then(({ instance }) => process.exit(wasi.start(instance)))
  .catch((err) => {
    console.error(err);
    process.exit(2);
  });
