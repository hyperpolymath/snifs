// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
// Minimal WASI runner for `zig test -target wasm32-wasi` binaries: node wasi-run.js <file.wasm>
// Exit status is the test binary's (non-zero if any test failed).
// The argument must be a `.wasm` regular file inside the current directory.
const { WASI } = require('node:wasi');
const fs = require('node:fs');
const path = require('node:path');

const target = path.resolve(process.cwd(), process.argv[2] ?? '');
const inside = path.relative(process.cwd(), target);
if (!target.endsWith('.wasm') || inside.startsWith('..') || path.isAbsolute(inside) || !fs.statSync(target, { throwIfNoEntry: false })?.isFile()) {
  console.error('wasi-run: expected a .wasm regular file inside the current directory');
  process.exit(2);
}

const wasi = new WASI({ version: 'preview1', args: ['test'], returnOnExit: true });
WebAssembly.instantiate(fs.readFileSync(target), wasi.getImportObject())
  .then(({ instance }) => process.exit(wasi.start(instance)))
  .catch((err) => {
    console.error(err);
    process.exit(2);
  });
