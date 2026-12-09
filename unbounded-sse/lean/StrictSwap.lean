import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic
import Quantitative

/-!
# Strict sum-swap equilibrium from geometric counting bounds

This file uses actual finite simple graphs and Mathlib's shortest-path distance.
It checks the loss-versus-savings argument and its implication for legal edge
swaps. The flag construction and its geometric counting estimates are not proved
here: they remain explicit hypotheses of the final conditional theorem.
-/

namespace UnboundedSSE

open scoped BigOperators Sym2

universe u
variable {V : Type u}

/-- Sum of shortest-path distances from the acting vertex. All applications below
require the original and modified graphs to be connected. -/
noncomputable def cost [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ z : V, G.dist v z

/-- Delete the old incident edge and add the proposed new incident edge. -/
def swapGraph (G : SimpleGraph V) (v a b : V) : SimpleGraph V :=
  G.deleteEdges {s(v, a)} ⊔ SimpleGraph.edge v b

/-- A nontrivial swap whose resulting graph remains connected. -/
def IsLegalSwap (G : SimpleGraph V) (v a b : V) : Prop :=
  G.Adj v a ∧ v ≠ b ∧ ¬G.Adj v b ∧ (swapGraph G v a b).Connected

/-- Every legal nontrivial swap strictly increases the acting vertex's cost. -/
def IsStrictSSE [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ ⦃v a b : V⦄, IsLegalSwap G v a b →
    cost G v < cost (swapGraph G v a b) v

/-- The usual weak sum-swap equilibrium predicate. -/
def IsSSE [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ ⦃v a b : V⦄, IsLegalSwap G v a b →
    cost G v ≤ cost (swapGraph G v a b) v

theorem IsStrictSSE.isSSE [Fintype V] {G : SimpleGraph V}
    (h : IsStrictSSE G) : IsSSE G :=
  ⟨h.1, fun _ _ _ hs => Nat.le_of_lt (h.2 hs)⟩

@[simp] theorem swapGraph_adj_iff {G : SimpleGraph V} {v a b x y : V} :
    (swapGraph G v a b).Adj x y ↔
      (G.Adj x y ∧ s(x, y) ≠ s(v, a)) ∨
        ((x = v ∧ y = b ∨ x = b ∧ y = v) ∧ x ≠ y) := by
  simp [swapGraph, SimpleGraph.edge_adj]

theorem swapGraph_adj_new {G : SimpleGraph V} {v a b : V} (hvb : v ≠ b) :
    (swapGraph G v a b).Adj v b := by
  simp [swapGraph, SimpleGraph.edge_adj, hvb]

/-- A walk avoiding the actor survives deletion of an edge incident to it. -/
def transferWalkSwapGraph {G : SimpleGraph V} {x y v a b : V}
    (p : G.Walk x y) (hv : v ∉ p.support) :
    (swapGraph G v a b).Walk x y :=
  p.transfer _ fun e he ↦ by
    have heG : e ∈ G.edgeSet := p.edges_subset_edgeSet he
    have hne : e ≠ s(v, a) := by
      intro hev
      subst e
      exact hv (p.fst_mem_support_of_mem_edges he)
    simp only [swapGraph, SimpleGraph.edgeSet_sup,
      SimpleGraph.edgeSet_deleteEdges, Set.mem_union, Set.mem_sdiff]
    exact Or.inl ⟨heG, hne⟩

@[simp] theorem length_transferWalkSwapGraph {G : SimpleGraph V}
    {x y v a b : V} (p : G.Walk x y) (hv : v ∉ p.support) :
    (transferWalkSwapGraph p hv (a := a) (b := b)).length = p.length := by
  simp [transferWalkSwapGraph]

theorem swapGraph_dist_le_of_geodesic_avoids {G : SimpleGraph V}
    {x y v a b : V} (p : G.Walk x y) (hp : p.length = G.dist x y)
    (hv : v ∉ p.support) :
    (swapGraph G v a b).dist x y ≤ G.dist x y := by
  rw [← hp]
  simpa using SimpleGraph.dist_le
    (transferWalkSwapGraph p hv (a := a) (b := b))

section Accounting
variable [Fintype V]

/-- Total positive distance increase, using truncated natural subtraction. -/
noncomputable def worsening (before after : V → ℕ) : ℕ :=
  ∑ x, (after x - before x)

/-- Total positive distance decrease. -/
noncomputable def savings (before after : V → ℕ) : ℕ :=
  ∑ x, (before x - after x)

/-- Exact accounting, including vertices with unchanged distance. -/
theorem distance_sum_balance (before after : V → ℕ) :
    (∑ x, after x) + savings before after =
      (∑ x, before x) + worsening before after := by
  have hp : ∀ x, after x + (before x - after x) =
      before x + (after x - before x) := by intro x; omega
  have hs : (∑ x, (after x + (before x - after x))) =
      ∑ x, (before x + (after x - before x)) :=
    Finset.sum_congr rfl (fun x _ => hp x)
  simpa only [Finset.sum_add_distrib, savings, worsening] using hs

theorem distance_sum_lt_of_savings_lt_worsening (before after : V → ℕ)
    (h : savings before after < worsening before after) :
    (∑ x, before x) < ∑ x, after x := by
  have hb := distance_sum_balance before after
  omega

/-- Each witness with strictly increased distance contributes at least one unit
to total worsening. -/
theorem card_le_worsening (before after : V → ℕ) (W : Finset V)
    (hw : ∀ x ∈ W, before x < after x) :
    W.card ≤ worsening before after := by
  classical
  calc
    W.card = ∑ x ∈ W, (1 : ℕ) := by simp
    _ ≤ ∑ x ∈ W, (after x - before x) := by
      apply Finset.sum_le_sum
      intro x hx
      have := hw x hx
      omega
    _ ≤ ∑ x, (after x - before x) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ W)
    _ = worsening before after := rfl

theorem distance_sum_lt_of_witnesses (before after : V → ℕ) (W : Finset V)
    (hw : ∀ x ∈ W, before x < after x)
    (hs : savings before after < W.card) :
    (∑ x, before x) < ∑ x, after x :=
  distance_sum_lt_of_savings_lt_worsening before after
    (lt_of_lt_of_le hs (card_le_worsening before after W hw))

end Accounting

section GraphCriterion
variable [Fintype V]

/-- A concrete finite set of worsened destinations pays for all savings. -/
theorem cost_lt_of_witnesses {G H : SimpleGraph V} {v : V} (W : Finset V)
    (hw : ∀ x ∈ W, G.dist v x < H.dist v x)
    (hs : savings (G.dist v) (H.dist v) < W.card) :
    cost G v < cost H v :=
  distance_sum_lt_of_witnesses (G.dist v) (H.dist v) W hw hs

/-- A finite witness criterion for strict equilibrium, independent of the flag
construction and its parameter choices. -/
theorem strictSSE_of_witnesses {G : SimpleGraph V} (hconn : G.Connected)
    (h : ∀ ⦃v a b : V⦄, IsLegalSwap G v a b →
      ∃ W : Finset V,
        (∀ x ∈ W, G.dist v x < (swapGraph G v a b).dist v x) ∧
        savings (G.dist v) ((swapGraph G v a b).dist v) < W.card) :
    IsStrictSSE G := by
  refine ⟨hconn, ?_⟩
  intro v a b hlegal
  obtain ⟨W, hw, hs⟩ := h hlegal
  exact cost_lt_of_witnesses W hw hs

/-- The numerical estimates in the paper, connected to actual graph distances. -/
theorem cost_lt_of_geometric_bounds {G H : SimpleGraph V} {v : V}
    {q k : ℕ} (hq : 64 ≤ q) (hk : 2 ≤ k)
    {Q : ℚ} (hQ : 0 < Q)
    (hw : Quantitative.lossCoefficient q k * Q ≤
      (worsening (G.dist v) (H.dist v) : ℚ))
    (hs : (savings (G.dist v) (H.dist v) : ℚ) ≤
      Quantitative.savingsCoefficient q k * Q) :
    cost G v < cost H v := by
  have h := Quantitative.strict_comparison hq hk hQ hw hs
  have hn : savings (G.dist v) (H.dist v) < worsening (G.dist v) (H.dist v) := by
    exact_mod_cast h
  exact distance_sum_lt_of_savings_lt_worsening _ _ hn

/-- Conditional strict equilibrium theorem. Its explicit inputs are the
geometric loss/savings estimates for each legal swap. Downstream modules prove
these estimates for the actual flag construction and discharge them in Main. -/
theorem strictSSE_of_geometric_bounds {G : SimpleGraph V}
    (hconn : G.Connected) {q k : ℕ} (hq : 64 ≤ q) (hk : 2 ≤ k)
    {Q : ℚ} (hQ : 0 < Q)
    (hw : ∀ ⦃v a b : V⦄, IsLegalSwap G v a b →
      Quantitative.lossCoefficient q k * Q ≤
        (worsening (G.dist v) ((swapGraph G v a b).dist v) : ℚ))
    (hs : ∀ ⦃v a b : V⦄, IsLegalSwap G v a b →
      (savings (G.dist v) ((swapGraph G v a b).dist v) : ℚ) ≤
        Quantitative.savingsCoefficient q k * Q) :
    IsStrictSSE G := by
  refine ⟨hconn, ?_⟩
  intro v a b hlegal
  exact cost_lt_of_geometric_bounds hq hk hQ (hw hlegal) (hs hlegal)

end GraphCriterion
end UnboundedSSE

#print axioms UnboundedSSE.distance_sum_balance
#print axioms UnboundedSSE.strictSSE_of_witnesses
#print axioms UnboundedSSE.strictSSE_of_geometric_bounds
