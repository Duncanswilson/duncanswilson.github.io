# Independent audit of the Lean formalization

Date: 8 December 2026

## Result

The final `Main.lean` passed an independent Lean 4.33.0 compilation against the
prepared dependencies. The checked main statements concern the actual
finite-field flag graphs, and have no remaining witness-count, separation,
short-endpoint, routing, or equilibrium assumptions.

No mathematical or semantic mismatch was found in the reviewed construction
and proof chain. Inspection of all 63 local and vendored Lean source files found
no `sorry`, `admit`, `native_decide`, custom `axiom`, or unsafe proof mechanism.

The independent main-file check is distinct from the complete source rebuild
performed during final packaging. Consult the accompanying compiler log for
that rebuild and its result.

## Model and definitions checked

The graph is a finite, simple, undirected graph with unit edge lengths. An
actor's cost is the sum of Mathlib shortest-path distances to every vertex.
A swap deletes one incident edge and adds an absent edge to a distinct vertex.
The equilibrium predicate requires the starting graph to be connected and
requires every connected swap result to have strictly larger actor cost.

Restricting this comparison to connected results matches the written proof's
convention that disconnected results have infinite cost. The proof does not
use Mathlib's finite-valued distance for an unreachable destination to justify
a profitable swap.

The constructed vertices are actual nested subspaces of
`Fin (2*k+1) → K`, with prescribed even ranks. Orthogonal complements under the
ordinary dot product give the even/odd polarity. Adjacency is interleaving with
the other vertex's polar flag, with loops removed. Nondegeneracy and polarity
are proved over arbitrary fields, including characteristic two. The concrete
field `GF64` is `GaloisField 2 6`, with cardinality 64 proved in Lean.

## Main statements checked

| Declaration | Checked conclusion and assumptions |
|---|---|
| `UnboundedSSE.flagGraph_isStrictSSE` | The actual folded graph is a strict SSE for every finite field of cardinality at least 64 and every `k >= 2`. |
| `UnboundedSSE.flagGraph_diameter` | The same graph has diameter exactly `2*k`, under the same parameter assumptions. |
| `UnboundedSSE.flagGraph_main` | Combines strict equilibrium, exact diameter, exact vertex-order formula, and the two possible degree values for the same graph. |
| `UnboundedSSE.graph64_isStrictSSE` | Specializes strict equilibrium to the concrete field GF(64). |
| `UnboundedSSE.strictSSE_unbounded_diameter` | For every natural-number bound, supplies a member of the actual GF(64) family whose diameter exceeds it. |
| `UnboundedSSE.graph64_sharp_asymptotic` | For the actual GF(64) graphs and their actual vertex cardinalities, the ratio `D / sqrt(log_2 n)` tends to `1/sqrt(3)`. |

The lower bound is witnessed along this infinite family. It does not state
that every equilibrium has large diameter, or supply a matching universal
upper bound.

## Geometric and counting links reviewed

- **Routing and walks:** the full-flag sorting route is connected to the actual
  half-flags and folded graph. Walk lifting preserves length and the required
  parity. Projection deletes stationary steps and cannot increase length.
- **Necessary intersections:** short odd-to-even incidence walks force the
  specified endpoint subspaces to intersect nontrivially. This is proved by
  transporting subspaces along actual walks and splitting those walks.
- **Private witnesses:** explicit basis witnesses identify the unique possible
  first odd neighbor. A different odd neighbor is constructed explicitly.
  Together with the proved routing bound and exclusion of the actor's polar
  center, this gives the exact private-destination distance property.
- **Witness cardinality:** the counted objects are distinct actual even flags,
  rather than triangular matrices. The matrix action, stabilizer pattern, and
  orbit equivalence establish `Q = q^(2*k^2-k)`.
- **Uniform sampling:** every actual witness has exactly `q^(2*k)` representing
  unitriangular matrices. This proved fiber count transfers bounds on samples
  to bounds on distinct flags.
- **Separation:** the selected previous-column span excludes the current
  coordinate and remains unchanged when that coordinate is varied. Thus the
  conditional finite counts use the correct product fibers. Actual first-hit
  events are covered by the anchor event or by a later pivot event. Injective
  pivot labels and the finite geometric sum give `1/q + 1/(q-1)`.
- **Changes of coordinates:** arbitrary linear equivalences preserve
  incidence and its reachability sets. The proof does not assume that an
  arbitrary linear equivalence commutes with the chosen polarity. Private
  destinations use the actual polar centers after choosing an adapted basis.
- **Short endpoints:** the Schubert cells are actual unitriangular orbits of
  coordinate-subspace families, with cardinality `q^(inversions)`. Intersection
  dimensions determine pivot prefixes. A single-rank change increases
  inversion number by at most one. Gallery counts are transported bijectively
  from an arbitrary initial full flag to the standard flag.
- **Completion multiplicity:** endpoint sets are restricted to the even flag
  type, so completion fibers are disjoint. There is no extra factor of two
  from counting both parities of an incidence vertex.
- **Swap accounting:** recovering a private destination after deleting its
  required first edge forces the added edge to be first in a new shortest
  path. Its suffix lies in the original graph. The even suffix cap is
  `2*k-2`, and the odd suffix cap is `2*k-1`. Loss and savings are sums of the
  actual distance changes.
- **Size and asymptotics:** the exact flag-order formula is identified with
  the actual vertex cardinality. The normalized natural logarithm tends to
  `2*log(q)`, giving coefficient 12 for the base-two logarithm at `q = 64`.
  The final diameter theorem discharges the diameter identity used in the
  sharp ratio limit.

## Axiom audit

The final main theorems listed above were inspected with `#print axioms`.
Their only reported dependencies were:

```text
propext
Classical.choice
Quot.sound
```

These are the usual Lean/Mathlib foundations. No `sorryAx`, custom geometric
axiom, assumed graph-family existence, or assumed equilibrium theorem appeared.
Conditional helper theorems remain in the development, but their geometric
hypotheses are discharged by proved results before the main theorems are
derived.

## Source provenance and scope

The canonical vendored directory is `Vendor`, matching the
`Vendor.DegreeDiameter.*` import paths. The source tree contains
`Vendor/LICENSE` and `Vendor/PROVENANCE.md`, identifying the upstream flag
geometry, its source blobs, and compatibility changes.

This audit checks the formal statements and their correspondence to the
written argument. It does not establish historical novelty, authorship of the
supplied research note, or priority over other unpublished or published work.
