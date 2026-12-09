import SwapPaths

/-!
# Private destinations and loss accounting

These graph lemmas turn a private-first-edge property into an actual increase
of distance after a swap, except for destinations reached by a short suffix
from the added neighbor. The final lemma counts exclusions by a union bound.
No flag geometry or equilibrium conclusion is assumed.
-/

namespace UnboundedSSE
open scoped Sym2
universe u
variable {V : Type u}

/-- A destination at distance `D` for which every alternative first neighbor
is at distance at least `D`. Thus every shortest route starts through `a`. -/
def PrivateDestination (G : SimpleGraph V) (v a x : V) (D : ℕ) : Prop :=
  G.dist v x = D ∧ ∀ c, G.Adj v c → c ≠ a → D ≤ G.dist c x

/-- Any route recovering a private destination after deleting its first edge
must start through the newly added edge. Its suffix uses only original edges. -/
theorem private_recovered_exists_original_suffix {G : SimpleGraph V}
    {v a b x : V} {D : ℕ} (hlegal : IsLegalSwap G v a b)
    (hD : 0 < D) (hprivate : PrivateDestination G v a x D)
    (hrecovered : (swapGraph G v a b).dist v x ≤ D) :
    ∃ p : G.Walk b x, p.IsPath ∧ v ∉ p.support ∧
      1 + p.length = (swapGraph G v a b).dist v x := by
  obtain ⟨p, hpPath, hpLen⟩ := hlegal.2.2.2.exists_path_of_dist v x
  cases p with
  | nil =>
    have hzero : D = 0 := by simpa using hprivate.1.symm
    omega
  | @cons v c x hfirst tail =>
    have htail := (SimpleGraph.Walk.cons_isPath_iff hfirst tail).mp hpPath
    let r : G.Walk c x := transferSwapWalkAvoidingActor tail htail.2
    have hlen : 1 + r.length = (swapGraph G v a b).dist v x := by
      simpa [r, Nat.add_comm] using hpLen
    have hcb : c = b := by
      rcases swapGraph_adj_iff.mp hfirst with hOld | hNew
      · have hca : c ≠ a := by
          intro h
          subst c
          exact hOld.2 rfl
        have hd := hprivate.2 c hOld.1 hca
        have hr := SimpleGraph.dist_le r
        omega
      · rcases hNew.1 with hdir | hrev
        · exact hdir.2
        · exact False.elim (hlegal.2.1 hrev.1)
    subst c
    refine ⟨r, ?_, ?_, hlen⟩
    · exact SimpleGraph.Walk.IsPath.transfer _ htail.1
    · simpa [r] using htail.2

/-- Excluding every original suffix of length below `D` forces a private
destination to become strictly farther away. -/
theorem private_distance_increases_of_no_short_suffix {G : SimpleGraph V}
    {v a b x : V} {D : ℕ} (hlegal : IsLegalSwap G v a b)
    (hD : 0 < D) (hprivate : PrivateDestination G v a x D)
    (hno : ∀ p : G.Walk b x, D ≤ p.length) :
    G.dist v x < (swapGraph G v a b).dist v x := by
  rw [hprivate.1]
  by_contra h
  have hle : (swapGraph G v a b).dist v x ≤ D := by omega
  obtain ⟨p, _, _, hp⟩ := private_recovered_exists_original_suffix hlegal hD hprivate hle
  have hn := hno p
  omega

section Counting
variable [Fintype V]

/-- Count a witness set after removing three arbitrary exceptional sets.
Overlap is allowed and only improves the bound. -/
theorem witnesses_le_exclusions_add_worsening
    (before after : V → ℕ) (W A B E : Finset V)
    (hw : ∀ x ∈ W, x ∉ A → x ∉ B → x ∉ E → before x < after x) :
    W.card ≤ A.card + B.card + E.card + worsening before after := by
  classical
  let T := Finset.univ.filter (fun x => before x < after x)
  have hsub : W ⊆ A ∪ B ∪ E ∪ T := by
    intro x hx
    by_cases ha : x ∈ A
    · simp [ha]
    by_cases hb : x ∈ B
    · simp [hb]
    by_cases he : x ∈ E
    · simp [he]
    have ht : x ∈ T := by simp [T, hw x hx ha hb he]
    simp [ht]
  have hcard := Finset.card_le_card hsub
  have h1 := Finset.card_union_le A B
  have h2 := Finset.card_union_le (A ∪ B) E
  have h3 := Finset.card_union_le (A ∪ B ∪ E) T
  have ht : T.card ≤ worsening before after :=
    card_le_worsening before after T (by intro x hx; simpa [T] using hx)
  omega

/-- The note's lower loss coefficient follows from its two separation bounds
and one short-endpoint exclusion bound, for the actual witness set. -/
theorem loss_bound_of_witness_exclusions
    (before after : V → ℕ) (W A B E : Finset V) {q k : ℕ}
    (hw : ∀ x ∈ W, x ∉ A → x ∉ B → x ∉ E → before x < after x)
    (ha : (A.card : ℚ) ≤ Quantitative.separationFraction q * W.card)
    (hb : (B.card : ℚ) ≤ Quantitative.separationFraction q * W.card)
    (he : (E.card : ℚ) ≤ Quantitative.endpointFactor q k * W.card) :
    Quantitative.lossCoefficient q k * W.card ≤ (worsening before after : ℚ) := by
  have hc := witnesses_le_exclusions_add_worsening before after W A B E hw
  have hc' : (W.card : ℚ) ≤ A.card + B.card + E.card + worsening before after := by
    exact_mod_cast hc
  unfold Quantitative.lossCoefficient
  nlinarith

end Counting
end UnboundedSSE

#print axioms UnboundedSSE.private_recovered_exists_original_suffix
#print axioms UnboundedSSE.loss_bound_of_witness_exclusions
