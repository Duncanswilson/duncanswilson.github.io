# Complete Lean formalization

The full construction theorem is proved in `lean/Main.lean`. The actual finite
field, flag vertices, graph edges, shortest-path distances, legal swaps,
witnesses, and counting sets appear in the checked definitions. No geometric
estimate is left as an assumption of the final result.

## Main results

All names below are in the namespace `UnboundedSSE`.

| Theorem | Verified conclusion |
|---|---|
| `flagGraph_main` | For every finite field K with cardinality at least 64 and k >= 2, the actual graph is a strict SSE, has diameter 2k, has the stated exact order, and has degrees (q+1)^k or (q+1)^k-1. |
| `flagGraph_isStrictSSE` | Every legal nontrivial swap strictly increases the acting vertex's actual sum of graph distances. |
| `flagGraph_diameter` | The actual diameter equals 2k. |
| `graph64_isStrictSSE` | The concrete GF(64) graph is a strict SSE for every k >= 2. |
| `strictSSE_unbounded_diameter` | For every natural bound, an explicit member of that strict-equilibrium family has larger diameter. |
| `graph64_order` | The actual vertex cardinality equals the stated q-factorial quotient at q = 64. |
| `graph64_sharp_asymptotic` | Actual diameter divided by sqrt(log_2(actual vertex count)) tends to 1/sqrt(3). |

The generic field theorem assumes only the finite-field structure, q >= 64, and
k >= 2. The concrete GF(64) results construct the field and prove its cardinality
64 and characteristic two.

## Proof map

| Written argument | Main Lean modules |
|---|---|
| Actual flags, polarity, incidence, folded graph | `Geometry/Flags`, `CoordinateFlags`, `Walks`, `GF64` |
| Common basis, sorting route, connectedness, diameter upper bound | `Completion`, `Routing`, `AdaptedBasis`, attributed `Vendor/DegreeDiameter` modules |
| Short-walk intersection condition | `Intersection` |
| Actual witness flag and unique first center | `Witnesses`, `WitnessCoordinates`, `PrivateDestinations`, `WitnessReachability` |
| Exactly 2k free stabilizer entries and orbit size q^(2k^2-k) | `WitnessCount`, `WitnessOrbit`, `WitnessFlagsOrbit` |
| Equal sampling fibers | `WitnessUniformity`, `WitnessFlagsUniformity` |
| Affine slices, independent columns, first-intersection events | `Separation`, `Exposure`, `ColumnExposure`, `SelectedColumns`, `SeparationBound` |
| Pivot charging and the full overlap bound | `RankProfile`, `PivotSum`, `SeparationSummation`, `WitnessSeparation` |
| Permutations and weighted inversion estimate | `PermutationInversions`, `PermutationSteps`, `PermutationPrefixes` |
| Actual cells of size q^inv and their coverage | `SchubertCover`, `SchubertCells`, `CellPosition` |
| Short-path endpoint count | `Gallery`, `FlagTransport`, `CompletionFibers`, `EndpointCount`, `EndpointAlgebra` |
| Coordinate changes for each actual edge | `HalfFlagTransport`, `Construction` |
| Swap paths, private losses, and total savings | `StrictSwap`, `SwapPaths`, `PrivateWitness`, `FiniteLayers`, `SwapGeometry`, `WalkPadding`, `EquilibriumCriterion` |
| Uniform numerical strictness margin | `Quantitative` |
| Exact order, degrees, and sharp asymptotic | `GraphOrder`, `GraphDegree`, `Consequences`, `SharpAsymptotic` |
| Final construction theorem | `Main` |

Names without a directory in the table are under `lean/Geometry/`, except the
explicit top-level accounting, numerical, and final modules.

The formal proof reorganizes one part of the exposition: general routing plus
the unique-center lemma supplies witness reachability, avoiding a separate
formalization of the special reversed-order sorting route. It proves the same
construction and conclusions.

## Model conventions

Graphs are finite, simple, undirected, and unweighted. A nontrivial swap deletes
an existing edge incident to the actor and adds an absent edge to a different
vertex. Costs are sums of actual Mathlib shortest-path distances.

The strict-equilibrium predicate requires the original graph to be connected
and checks every swap whose resulting graph is connected. This agrees with the
written convention that a disconnected result has infinite cost and therefore
cannot improve the actor's finite starting cost. It avoids using finite-valued
graph distance at unreachable vertices.

Changing coordinates preserves the bipartite incidence graph. The development
does not assume that an arbitrary linear equivalence commutes with the chosen
dot-product polarity. Private witnesses are applied to the actual polar
centers in the constructed graph.

## Verification and trust

The project pins Lean 4.33.0 and Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d`. Every local and vendored Lean module is
checked from source; the complete build output is in `validation/lean-check.log`.
The final theorem dependency audits are in `validation/main-axioms.log`.

The main theorems depend only on the usual Lean foundations:
`propext`, `Classical.choice`, and `Quot.sound`. There are no `sorry` or `admit`
placeholders, custom axioms, or `native_decide` calls in the local or vendored
proof sources. Intermediate conditional criteria remain useful lemmas, but
`Main.lean` discharges all their geometric hypotheses using proved results.

This establishes the stated mathematics within Lean and Mathlib's foundations.
Historical novelty and priority are separate questions and were not certified
by this formalization.
