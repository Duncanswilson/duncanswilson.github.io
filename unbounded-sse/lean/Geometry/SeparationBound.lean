import Geometry.SelectedColumns
import Geometry.WitnessCoordinates
import Geometry.PivotSum

/-!
# Separation bound for independent triangular samples

The proof exposes the selected basis columns in order. The first responsible
column is either the anchor or a pivot of the rival subspace; distinct pivots
receive distinct inverse-power charges.
-/

noncomputable section
namespace UnboundedSSE.Geometry.Separation
open Module Submodule

variable (K : Type*) [Field K] (n : ℕ)

/-- This column creates the first nonzero intersection. -/
def FirstAt (a : ℕ) (W : Submodule K (Fin n → K)) (j : Fin n)
    (samples : ColumnSamples K n) : Prop :=
  Disjoint W (selectedSpan K n a samples j.val) ∧
    W ⊓ (selectedSpan K n a samples j.val ⊔
      span K {exposedColumn K n j (samples j)}) ≠ ⊥

/-- Later first-intersection events have the claimed inverse-power bound,
uniformly over all other sampled columns. -/
theorem card_later_firstAt_scaled_le [Finite K] (a : ℕ) (W : Submodule K (Fin n → K))
    (hW : finrank K W = a+1) (j : Fin n) (haj : a+2 ≤ j.val) :
    Nat.card K ^ (a+1 - finrank K ↥(W ⊓ columnPrefix K n j.val)) *
      Nat.card {s : ColumnSamples K n // FirstAt K n a W j s} ≤ Nat.card (ColumnSamples K n) := by
  classical
  apply card_pi_event_scaled_le (fun i : Fin n ↦ Fin i.val → K) j
  intro rest
  let A := selectedSpan K n a (insertColumn K n j rest 0) j.val
  have hA (b : Fin j.val → K) :
      selectedSpan K n a (insertColumn K n j rest b) j.val = A :=
    selectedSpan_insertColumn K n a j rest b 0
  have hAU : A ≤ columnPrefix K n j.val := selectedSpan_le_prefix K n a _ _
  have hdimA : finrank K A ≤ j.val-a-1 := finrank_selectedSpan_le K n a _ j haj
  have hd : finrank K ↥(W ⊓ columnPrefix K n j.val) ≤ a+1 := by
    rw [← hW]
    exact Submodule.finrank_mono inf_le_left
  by_cases hdis : Disjoint W A
  · let f : {b : Fin j.val → K // FirstAt K n a W j (insertColumn K n j rest b)} →
        {b : Fin j.val → K // W ⊓ (A ⊔ span K {exposedColumn K n j b}) ≠ ⊥} :=
      fun b ↦ ⟨b.val, by simpa [FirstAt, hA] using b.property.2⟩
    have hf : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      simpa [f] using congrArg
        (fun z : {b : Fin j.val → K // W ⊓ (A ⊔ span K {exposedColumn K n j b}) ≠ ⊥} ↦ z.val) h
    have hc := Nat.card_le_card_of_injective f hf
    have hb := fresh_column_event_bound K n j W A hAU hdis
      (a+1-finrank K ↥(W ⊓ columnPrefix K n j.val)) (by rw [inf_comm (columnPrefix K n j.val) W]; omega)
    exact (Nat.mul_le_mul_left _ hc).trans hb
  · have : IsEmpty {b : Fin j.val → K // FirstAt K n a W j (insertColumn K n j rest b)} := by
      constructor
      intro b
      apply hdis
      simpa [hA] using b.property.1
    change Nat.card K ^ _ * Nat.card {b : Fin j.val → K // FirstAt K n a W j (insertColumn K n j rest b)} ≤ _
    simp

/-- The anchor column is charged at most `1/q`. -/
theorem card_anchor_scaled_le [Finite K] (j : Fin n) (W : Submodule K (Fin n → K))
    (hd : finrank K ↥(columnPrefix K n j.val ⊔ span K {Pi.single j 1}) = finrank K W)
    (hne : columnPrefix K n j.val ⊔ span K {Pi.single j 1} ≠ W) :
    Nat.card K * Nat.card {s : ColumnSamples K n // exposedColumn K n j (s j) ∈ W} ≤
      Nat.card (ColumnSamples K n) := by
  apply card_pi_event_scaled_le (fun i : Fin n ↦ Fin i.val → K) j
  intro rest
  simpa using first_column_event_bound K n j W hd hne

section OddDimension
variable (k : ℕ)

abbrev standardBasis := Pi.basisFun K (Fin (2*k+1))

theorem columnPrefix_eq_basisPrefix (r : ℕ) :
    columnPrefix K (2*k+1) r = basisPrefix K k (standardBasis K k) r :=
  (basisPrefix_standard_eq_coordinateSupport K k r).symm

theorem columnPrefix_succ (j : Fin (2*k+1)) :
    columnPrefix K (2*k+1) (j.val+1) =
      columnPrefix K (2*k+1) j.val ⊔ span K {Pi.single j 1} := by
  rw [columnPrefix_eq_basisPrefix, columnPrefix_eq_basisPrefix,
    basisPrefix_succ]
  congr 2
  ext i
  simp [standardBasis, Pi.basisFun_apply]

/-- Every bad completed sample is covered by the anchor event or by a later
first-intersection event at an actual pivot of `W`. -/
theorem actual_first_events_cover (anchor : Fin (2*k+1))
    (W : Submodule K (Ambient K k)) (s : ColumnSamples K (2*k+1))
    (h : W ⊓ selectedSpan K (2*k+1) anchor.val s (2*k+1) ≠ ⊥) :
    exposedColumn K (2*k+1) anchor (s anchor) ∈ W ∨
      ∃ j : Pivot K k (standardBasis K k) W,
        anchor.val+2 ≤ j.val.val ∧ FirstAt K (2*k+1) anchor.val W j.val s := by
  obtain ⟨j,hsel,hdis,hnew⟩ := exists_first_intersection K (2*k+1) anchor.val s W h
  rcases hsel with hja|hja
  · have he : j = anchor := Fin.ext hja
    subst j
    left
    rw [selectedSpan_anchor] at hdis hnew
    simpa using new_intersection_mem_sup W ⊥
      (exposedColumn K (2*k+1) anchor (s anchor)) hdis hnew
  · right
    have hp : IsPivot K k (standardBasis K k) W j := by
      apply first_intersection_forces_pivot K k (standardBasis K k) W
        (selectedSpan K (2*k+1) anchor.val s j.val) j
        (exposedColumn K (2*k+1) j (s j))
      · rw [← columnPrefix_eq_basisPrefix]
        exact selectedSpan_le_prefix K (2*k+1) anchor.val s j.val
      · rw [← columnPrefix_eq_basisPrefix]
        exact exposedColumn_mem_succ K (2*k+1) j (s j)
      · rw [← columnPrefix_eq_basisPrefix]
        exact exposedColumn_not_mem K (2*k+1) j (s j)
      · exact new_intersection_mem_sup W _ _ hdis hnew
    exact ⟨⟨j,hp⟩,hja,hdis,hnew⟩

/-- The selected-span random variable is exactly the actual matrix witness
subspace, not an abstract replacement for it. -/
theorem selectedSpan_eq_witness_subspace (s : ColumnSamples K (2*k+1)) (i : Fin k) :
    selectedSpan K (2*k+1) (2*i.rev.val) s (2*k+1) =
      (witnessFlag K k (WitnessCount.upperBasis K (2*k+1)
        (columnsEquivUpper K (2*k+1) s))).subspace i := by
  rw [witnessFlag_upperBasis_subspace]
  unfold selectedSpan
  have hs : {j : Fin (2*k+1) | Selected (2*k+1) (2*i.rev.val) j ∧ j.val < 2*k+1} =
      witnessIndexSet k i := by
    ext j
    change ((j.val = 2*i.rev.val ∨ 2*i.rev.val+2 ≤ j.val) ∧ j.val < 2*k+1) ↔
      (j.val = 2*i.rev.val ∨ 2*i.rev.val+2 ≤ j.val)
    exact and_iff_left j.isLt
  rw [hs]
  rfl

end OddDimension
end UnboundedSSE.Geometry.Separation
