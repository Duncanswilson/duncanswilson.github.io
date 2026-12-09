# Strict sum-swap equilibria of unbounded diameter

The complete Lean 4 formalization of the supplied research note, together with
an expanded LaTeX proof.

For every finite field K with q = |K| >= 64 and every integer k >= 2, the actual
constructed graph is a strict sum-swap equilibrium with diameter 2k. Its vertex
count and degree alternatives are proved. Over GF(64), the family has unbounded
diameter and satisfies

    D / sqrt(log_2 n) -> 1 / sqrt(3).

These are results about actual finite graphs. The final theorems have no
unproved witness-count, separation, endpoint-count, routing, or existence
hypotheses.

## Files

- `latex/main.pdf` and `latex/main.tex`: the expanded written proof.
- `lean/Main.lean`: final theorems for the actual graphs.
- `lean/UnboundedSSE.lean`: the import root for the complete development.
- `FORMALIZATION.md`: theorem map, model conventions, and verification scope.
- `validation/lean-check.log`: complete clean source-build log.
- `validation/main-axioms.log`: final theorem axiom audit.
- `SHA256SUMS`: hashes of the packaged files.

## Build

Lean 4.33.0 and Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d` are pinned. With Lean's elan manager
installed, run these commands from `lean/`:

```sh
lake exe cache get
lake build
```

The preparation environment also supports `sh check-local.sh --all`, which
checks every local module in dependency order. See `lean/BUILD.md`.
For the PDF, run `pdflatex main.tex` twice from `latex/`.

## Provenance and interpretation

The argument comes from the supplied five-page note, *Strict sum-swap equilibria
of unbounded diameter* (8 December 2026); its author was not identified in the
artifact. No historical-priority claim is made.

The development reuses attributed Lean proofs of common-basis routing and flag
enumeration from Wouter Cames van Batenburg's `wewantmoore` repository. Their
Apache-2.0 license, exact source hashes, and modifications are recorded under
`lean/Vendor/`. Those sources are included and checked locally.

The lower bound holds along this infinite family of equilibria. It does not
say that every equilibrium has large diameter or establish a matching universal
upper bound. The degrees grow with k.
