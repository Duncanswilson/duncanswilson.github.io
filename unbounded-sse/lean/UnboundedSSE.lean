import Main

/-!
# Strict sum-swap equilibria of unbounded diameter

This root imports the complete formalization. The main results are:

* `UnboundedSSE.flagGraph_main`: strict equilibrium, diameter `2*k`, exact
  order, and degree alternatives for the actual graph over every finite field
  of cardinality at least 64, for k ≥ 2.
* `UnboundedSSE.strictSSE_unbounded_diameter`: an explicit unbounded family
  over GF(64).
* `UnboundedSSE.graph64_sharp_asymptotic`: the actual diameter divided by
  sqrt(log₂ n) tends to 1/sqrt3.

All geometric and counting inputs are proved in the imported modules.
See `../FORMALIZATION.md` for the proof map and validation details.
-/

#print axioms UnboundedSSE.flagGraph_main
#print axioms UnboundedSSE.strictSSE_unbounded_diameter
#print axioms UnboundedSSE.graph64_sharp_asymptotic
