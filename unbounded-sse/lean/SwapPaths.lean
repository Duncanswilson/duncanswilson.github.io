import StrictSwap

/-!
# Improving swap paths

An improved destination can be reached by first traversing the newly added edge,
then following an actor-avoiding path consisting entirely of original edges.
This is an unconditional graph lemma; no property of the flag construction is
assumed here.
-/

namespace UnboundedSSE
open scoped Sym2
universe u
variable {V : Type u}

/-- A walk in the modified graph that avoids the actor cannot use the new edge,
so all its edges already belong to the original graph. -/
def transferSwapWalkAvoidingActor {G : SimpleGraph V} {v a b x y : V}
    (p : (swapGraph G v a b).Walk x y) (hv : v ∉ p.support) : G.Walk x y :=
  p.transfer G fun e he ↦ by
    have heS := p.edges_subset_edgeSet he
    simp only [swapGraph, SimpleGraph.edgeSet_sup,
      SimpleGraph.edgeSet_deleteEdges, Set.mem_union, Set.mem_sdiff] at heS
    rcases heS with heG | heNew
    · exact heG.1
    · have heq : e = s(v, b) := SimpleGraph.edgeSet_edge_subset heNew
      subst e
      exact False.elim (hv (p.fst_mem_support_of_mem_edges he))

@[simp] theorem length_transferSwapWalkAvoidingActor {G : SimpleGraph V}
    {v a b x y : V} (p : (swapGraph G v a b).Walk x y)
    (hv : v ∉ p.support) :
    (transferSwapWalkAvoidingActor p hv).length = p.length := by
  simp [transferSwapWalkAvoidingActor]

@[simp] theorem support_transferSwapWalkAvoidingActor {G : SimpleGraph V}
    {v a b x y : V} (p : (swapGraph G v a b).Walk x y)
    (hv : v ∉ p.support) :
    (transferSwapWalkAvoidingActor p hv).support = p.support := by
  simp [transferSwapWalkAvoidingActor]

/-- The tail of a shortest improving route is an original-graph path from the
new neighbor. Its length is exactly one less than the new distance. -/
theorem improved_exists_original_suffix {G : SimpleGraph V} {v a b x : V}
    (hlegal : IsLegalSwap G v a b)
    (himprove : (swapGraph G v a b).dist v x < G.dist v x) :
    ∃ p : G.Walk b x, p.IsPath ∧ v ∉ p.support ∧
      1 + p.length = (swapGraph G v a b).dist v x := by
  obtain ⟨p, hpPath, hpLen⟩ := hlegal.2.2.2.exists_path_of_dist v x
  cases p with
  | nil => simp at himprove
  | @cons v c x hfirst tail =>
    have htail := (SimpleGraph.Walk.cons_isPath_iff hfirst tail).mp hpPath
    let r : G.Walk c x := transferSwapWalkAvoidingActor tail htail.2
    have hfirstNotOld : ¬G.Adj v c := by
      intro hOld
      have hdist := SimpleGraph.dist_le (r.cons hOld)
      have hlen : (r.cons hOld).length = (swapGraph G v a b).dist v x := by
        simpa [r, Nat.add_comm] using hpLen
      rw [hlen] at hdist
      omega
    have hcb : c = b := by
      have h := (swapGraph_adj_iff.mp hfirst)
      rcases h with hOld | hNew
      · exact False.elim (hfirstNotOld hOld.1)
      · rcases hNew.1 with hdir | hrev
        · exact hdir.2
        · exact False.elim (hlegal.2.1 hrev.1)
    subst c
    refine ⟨r, ?_, ?_, ?_⟩
    · exact SimpleGraph.Walk.IsPath.transfer _ htail.1
    · simpa [r] using htail.2
    · simpa [r, Nat.add_comm] using hpLen

/-- Every positive saving is bounded by the shortcut through the new neighbor.
Deletion can only make the surviving suffix longer than the original distance. -/
theorem one_add_dist_new_neighbor_le_of_improved {G : SimpleGraph V}
    {v a b x : V} (hlegal : IsLegalSwap G v a b)
    (himprove : (swapGraph G v a b).dist v x < G.dist v x) :
    1 + G.dist b x ≤ (swapGraph G v a b).dist v x := by
  obtain ⟨p, _, _, hlen⟩ := improved_exists_original_suffix hlegal himprove
  have hdist := SimpleGraph.dist_le p
  omega

/-- Pointwise savings are bounded by those of the ideal shortcut in the
original metric, even though the swap also deletes an edge. -/
theorem pointwise_saving_le_shortcut_saving {G : SimpleGraph V}
    {v a b x : V} (hlegal : IsLegalSwap G v a b) :
    G.dist v x - (swapGraph G v a b).dist v x ≤
      G.dist v x - (1 + G.dist b x) := by
  by_cases himprove : (swapGraph G v a b).dist v x < G.dist v x
  · have h := one_add_dist_new_neighbor_le_of_improved hlegal himprove
    omega
  · omega

/-- A uniform old-distance bound reduces all possible savings to a sum depending
only on distances from the added neighbor. Geometric endpoint estimates can
therefore be applied to the original graph. -/
theorem savings_le_distance_deficit_sum [Fintype V] {G : SimpleGraph V}
    {v a b : V} (hlegal : IsLegalSwap G v a b)
    {D : ℕ} (hD : ∀ x, G.dist v x ≤ D) :
    savings (G.dist v) ((swapGraph G v a b).dist v) ≤
      ∑ x, (D - (1 + G.dist b x)) := by
  apply Finset.sum_le_sum
  intro x _
  have hs := pointwise_saving_le_shortcut_saving (x := x) hlegal
  have hd := hD x
  omega

end UnboundedSSE

#print axioms UnboundedSSE.improved_exists_original_suffix
#print axioms UnboundedSSE.one_add_dist_new_neighbor_le_of_improved
#print axioms UnboundedSSE.savings_le_distance_deficit_sum
