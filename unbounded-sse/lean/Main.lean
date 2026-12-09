import Geometry.Construction
import Geometry.EndpointCount
import Geometry.EndpointAlgebra
import Geometry.GraphDegree
import Geometry.SharpAsymptotic

/-!
# Strict sum-swap equilibria of unbounded diameter

The final theorems below concern the actual finite-field flag graphs. Every
geometric and counting estimate used in the proof is proved in the imported
modules. No witness-count, separation, endpoint-count, or equilibrium property
is assumed as a hypothesis.
-/

noncomputable section
namespace UnboundedSSE
open _root_.UnboundedSSE.Geometry
open Filter Topology

local instance mainFlagFintype (K : Type*) [Field K] [Finite K] (k : ℕ) :
    Fintype (EvenFlag K k) := Fintype.ofFinite _

/-- The actual flag graph is a strict sum-swap equilibrium over every finite
field of cardinality at least 64, for every rank parameter k ≥ 2. -/
theorem flagGraph_isStrictSSE (K : Type*) [Field K] [Finite K] (k : ℕ)
    (hq : 64 ≤ Nat.card K) (hk : 2 ≤ k) : IsStrictSSE (foldedGraph K k) := by
  apply strict_foldedGraph_of_uniform_witness_counts K k hq hk
    (show 0 < (Nat.card K)^(2*k^2-k) from pow_pos (by omega) _)
    (edgeWitnesses K k)
  · exact card_edgeWitnesses K k
  · exact edgeWitnesses_private K k (by omega)
  · intro u a ha z hz
    simpa only [Nat.cast_pow] using edgeWitnesses_separation K k u a ha z hz
  · intro x l hl
    have hb := EndpointCount.card_exactEvenEndpoints_bound K k l x (by omega)
    rw [endpoint_bound_identity (by omega : 2 ≤ Nat.card K) hk (by omega)] at hb
    exact hb

/-- The diameter attains the routing upper bound. -/
theorem flagGraph_diameter (K : Type*) [Field K] [Finite K] (k : ℕ)
    (hq : 64 ≤ Nat.card K) (hk : 2 ≤ k) : (foldedGraph K k).diam = 2*k := by
  apply diameter_eq_of_private_witness_counts K k hq hk
    (show 0 < (Nat.card K)^(2*k^2-k) from pow_pos (by omega) _)
    (edgeWitnesses K k)
  · exact card_edgeWitnesses K k
  · exact edgeWitnesses_private K k (by omega)
  · intro u a ha z hz
    simpa only [Nat.cast_pow] using edgeWitnesses_separation K k u a ha z hz

/-- The construction's strict equilibrium, exact diameter, exact order, and
degree alternatives, gathered for the same actual graph. -/
theorem flagGraph_main (K : Type*) [Field K] [Finite K] (k : ℕ)
    (hq : 64 ≤ Nat.card K) (hk : 2 ≤ k) :
    IsStrictSSE (foldedGraph K k) ∧
    (foldedGraph K k).diam = 2*k ∧
    Nat.card (EvenFlag K k) = Consequences.flagOrder (Nat.card K) k ∧
    ∀ P : EvenFlag K k,
      Nat.card ((foldedGraph K k).neighborSet P) = (Nat.card K+1)^k ∨
      Nat.card ((foldedGraph K k).neighborSet P) = (Nat.card K+1)^k-1 := by
  exact ⟨flagGraph_isStrictSSE K k hq hk, flagGraph_diameter K k hq hk,
    natCard_evenFlag_eq_flagOrder K k, natCard_folded_neighbors_eq_or K k⟩

/-- Concrete strict equilibria over the field GF(64). -/
theorem graph64_isStrictSSE (k : ℕ) (hk : 2 ≤ k) : IsStrictSSE (graph64 k) := by
  exact flagGraph_isStrictSSE GF64 k (by rw [GF64_card]) hk

theorem graph64_diameter (k : ℕ) (hk : 2 ≤ k) : (graph64 k).diam = 2*k :=
  flagGraph_diameter GF64 k (by rw [GF64_card]) hk

/-- An explicit unbounded family of finite connected strict equilibria. -/
theorem strictSSE_unbounded_diameter (bound : ℕ) :
    ∃ k : ℕ, 2 ≤ k ∧ IsStrictSSE (graph64 k) ∧ bound < (graph64 k).diam := by
  refine ⟨bound+2, by omega, graph64_isStrictSSE _ (by omega), ?_⟩
  rw [graph64_diameter _ (by omega)]
  omega

/-- Exact graph order, linked to the same actual family as the equilibrium theorem. -/
theorem graph64_order (k : ℕ) :
    Nat.card (EvenFlag GF64 k) = Consequences.flagOrder 64 k := natCard_graph64_vertices k

/-- The sharp coefficient in the note: D/sqrt(log₂ n) tends to 1/sqrt3. -/
theorem graph64_sharp_asymptotic :
    Tendsto (fun k : ℕ => ((graph64 k).diam : ℝ) /
      Real.sqrt (Real.logb 2 (Nat.card (EvenFlag GF64 k) : ℝ)))
      atTop (𝓝 (1 / Real.sqrt 3)) :=
  tendsto_graph64_diameter_ratio graph64_diameter

end UnboundedSSE

#print axioms UnboundedSSE.flagGraph_isStrictSSE
#print axioms UnboundedSSE.flagGraph_diameter
#print axioms UnboundedSSE.flagGraph_main
#print axioms UnboundedSSE.graph64_isStrictSSE
#print axioms UnboundedSSE.strictSSE_unbounded_diameter
#print axioms UnboundedSSE.graph64_sharp_asymptotic
