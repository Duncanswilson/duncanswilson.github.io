# Build and check

This project pins Lean **4.33.0** in `lean-toolchain` and Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d` (Mathlib v4.33.0) in
`lakefile.toml` and `lake-manifest.json`.

## Standard installation

With Lean's `elan` toolchain manager installed, run from this directory:

```sh
lake exe cache get
lake build
```

The lockfile fixes Mathlib and all its transitive Git dependencies. The first
build requires network access to retrieve the pinned toolchain, sources, and
Mathlib cache. `lake build` compiles the individual modules and the root
`UnboundedSSE.lean`.

## Existing offline environment

On the machine where these files were prepared, `lean-local.sh` uses the
already-available Lean compiler and Mathlib object files. The helper discovers
all local `.lean` files (including `Geometry` and `Vendor`), reads their local
imports, and compiles them in dependency order using one compiler at a time.
It never downloads dependencies or modifies the existing Mathlib installation.

```sh
# List the discovered dependency order; no compilation or file writes.
sh check-local.sh --plan

# Rebuild every source module, regardless of previous successful checks.
sh check-local.sh --all

# Reuse only verified unchanged outputs; rebuild changed modules and dependants.
sh check-local.sh --incremental
```

Incremental mode is the default. The first helper run compiles every module;
later runs compare source, dependency, environment, and output hashes. A failed
compile stops the build. Output files are replaced only after successful checks.
Finish source edits and any manual compiler runs before starting the helper.

The complete validation log is `.local-build/latest.log`; individual compiler
logs are in `.local-build/logs`. Pass `--log path/to/report.log` to choose a
different aggregate log. A final `PASS` line reports the number compiled and
reused. These generated logs and object files are local build artifacts.

`SSE_LEAN_BIN` and `SSE_MATHLIB_PROJECT` can override the compiler and local
Mathlib-project paths; see `ENVIRONMENT.md`. This offline wrapper does not
change the cached installation.

Successful compilation checks the statements expressed in these files.
It does not turn unproved hypotheses of a conditional theorem into proofs.
The accompanying documentation identifies any remaining mathematical inputs.
