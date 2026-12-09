# Lean verification environment

The files in this directory are checked with Lean 4.33.0 and Mathlib v4.33.0
(commit `db584cd6d46c92f209a44c0f1c829460d327499d`).

## Available offline compiler

Run `./lean-local.sh File.lean` from this directory. To produce an importable
compiled module, run `./lean-local.sh -o File.olean File.lean`.

The wrapper uses the already-installed compiler at
`/tmp/sse-degree-lean.Qy9SRdrG/lean-4.33.0-darwin_aarch64/bin/lean` and the
already-compiled dependencies under
`/Users/duncanwilson/src/gcp-instance/home/sse_search/formal/lean/.lake/packages`.
It does not modify either installation. Override `SSE_LEAN_BIN` and
`SSE_MATHLIB_PROJECT` to use another compatible local installation.

The Mathlib environment supports `Mathlib.Combinatorics.SimpleGraph.Metric`,
finite sums, and the standard Mathlib tactics. The wrapper deliberately does
not import the user's prior `SSEFormal` project: this project's statements
are defined in its own source files.

## Upstream construction

The related public project `https://github.com/woutercvb/wewantmoore` pins
Lean 4.32.2 and Mathlib commit `905b95818eb32af7874a58b427f50c1711a5e96c`.
Its existing results concern the partial-flag graph construction and routing.
They do not themselves establish the new sum-swap equilibrium theorem.
Any source adapted from that project must be compiled with the version used
here, and its provenance should be documented beside the adapted code.
