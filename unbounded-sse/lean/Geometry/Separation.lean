import Geometry.CoordinateFlags
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite affine counting for the separation argument

These lemmas count actual intersections of affine subspace translates with
linear subspaces. They are the counting ingredients for successive exposure
of upper-triangular basis columns; no separation conclusion is assumed.
-/

noncomputable section
namespace UnboundedSSE.Geometry.Separation
open Module Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Points of the translate `e + U` that lie in `W`. -/
abbrev Slice (U W : Submodule K V) (e : V) :=
  {x : V // x - e ∈ U ∧ x ∈ W}

/-- Translate a nonempty affine intersection to its direction subspace. -/
def sliceEquivInf (U W : Submodule K V) (e : V) (z : Slice U W e) :
    Slice U W e ≃ ↥(U ⊓ W) where
  toFun x := ⟨x.val - z.val, by
    constructor
    · have h := U.sub_mem x.property.1 z.property.1
      simpa only [sub_sub_sub_cancel_right, SetLike.mem_coe] using h
    · exact W.sub_mem x.property.2 z.property.2⟩
  invFun y := ⟨y.val + z.val, by
    constructor
    · have h := U.add_mem y.property.1 z.property.1
      simpa only [add_sub_assoc] using h
    · exact W.add_mem y.property.2 z.property.2⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv y := by apply Subtype.ext; simp

/-- Exact cardinality of a nonempty affine slice. -/
theorem card_slice_eq_card_inf (U W : Submodule K V) (e : V)
    (z : Slice U W e) : Nat.card (Slice U W e) = Nat.card ↥(U ⊓ W) :=
  Nat.card_congr (sliceEquivInf U W e z)

/-- Exact power-of-field-size count for a nonempty affine slice. -/
theorem card_slice_eq_pow [FiniteDimensional K V]
    (U W : Submodule K V) (e : V) (z : Slice U W e) :
    Nat.card (Slice U W e) = (Nat.card K) ^ finrank K ↥(U ⊓ W) := by
  rw [card_slice_eq_card_inf U W e z, Module.natCard_eq_pow_finrank (K := K) (V := ↥(U ⊓ W))]

/-- If a translate does not lie wholly in `W`, a nonempty intersection has a
proper direction subspace. -/
theorem inf_lt_of_slice_nonempty (U W : Submodule K V) (e : V)
    (hnot : ¬ U ⊔ span K {e} ≤ W) (z : Slice U W e) : U ⊓ W < U := by
  refine lt_of_le_of_ne inf_le_left ?_
  intro heq
  have hUW : U ≤ W := by rw [← heq]; exact inf_le_right
  apply hnot
  refine sup_le hUW (span_le.mpr ?_)
  intro x hx
  have hx' : x = e := by simpa using hx
  subst x
  have he := W.sub_mem z.property.2 (hUW z.property.1)
  simpa using he

/-- A proper affine slice occupies at most a `1 / #K` fraction of the
translation subspace. Multiplication avoids any rounding or division issue. -/
theorem field_card_mul_card_slice_le [Finite K] [FiniteDimensional K V]
    (U W : Submodule K V) (e : V)
    (hnot : ¬ U ⊔ span K {e} ≤ W) :
    Nat.card K * Nat.card (Slice U W e) ≤ Nat.card U := by
  classical
  by_cases h : Nonempty (Slice U W e)
  · let z := Classical.choice h
    have hd := Submodule.finrank_lt_finrank_of_lt (inf_lt_of_slice_nonempty U W e hnot z)
    rw [card_slice_eq_pow U W e z, Module.natCard_eq_pow_finrank (K := K) (V := U)]
    have hq : 0 < Nat.card K := Nat.card_pos
    calc
      Nat.card K * Nat.card K ^ finrank K ↥(U ⊓ W) =
          Nat.card K ^ (finrank K ↥(U ⊓ W) + 1) := by simp [pow_succ, Nat.mul_comm]
      _ ≤ Nat.card K ^ finrank K U := Nat.pow_le_pow_right hq hd
  · have : IsEmpty (Slice U W e) := not_nonempty_iff.mp h
    simp

/-- Equal-rank distinct subspaces cannot contain each other. -/
theorem not_le_of_same_rank_ne [FiniteDimensional K V]
    {T W : Submodule K V} (hd : finrank K T = finrank K W) (hne : T ≠ W) :
    ¬ T ≤ W := fun h ↦ hne (Submodule.eq_of_le_of_finrank_eq h hd)

/-- First-column estimate used in the separation lemma: if `W` has the same
rank as `U + <e>` but differs from it, at most one field-size fraction of
choices `e+u`, `u∈U`, belong to `W`. -/
theorem first_column_count [Finite K] [FiniteDimensional K V]
    (U W : Submodule K V) (e : V)
    (hd : finrank K ↥(U ⊔ span K {e}) = finrank K W)
    (hne : U ⊔ span K {e} ≠ W) :
    Nat.card K * Nat.card (Slice U W e) ≤ Nat.card U :=
  field_card_mul_card_slice_le U W e (not_le_of_same_rank_ne hd hne)

/-- If adding a line to `A` creates an intersection with a disjoint subspace
`W`, its generating vector lies in `W + A`. This is the first-intersection
criterion used when a new triangular column is exposed. -/
theorem new_intersection_mem_sup (W A : Submodule K V) (b : V)
    (hdis : Disjoint W A) (hnew : W ⊓ (A ⊔ span K {b}) ≠ ⊥) :
    b ∈ W ⊔ A := by
  obtain ⟨w, hw, hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnew
  obtain ⟨a, ha, cb, hcb, hab⟩ := Submodule.mem_sup.mp hw.2
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hcb
  have hc : c ≠ 0 := by
    intro hc
    have haw : a = w := by simpa [hc] using hab
    have hwA : w ∈ A := haw ▸ ha
    exact hnz (Submodule.disjoint_def.mp hdis w hw.1 hwA)
  have heq : c • b = w - a := by rw [← hab]; abel
  have hm : w - a ∈ W ⊔ A :=
    (W ⊔ A).sub_mem ((show W ≤ W ⊔ A from le_sup_left) hw.1)
      ((show A ≤ W ⊔ A from le_sup_right) ha)
  have hs := (W ⊔ A).smul_mem c⁻¹ hm
  simpa [← heq, smul_smul, inv_mul_cancel₀ hc] using hs

/-- The modular law makes the direction of the fresh-column slice explicit. -/
theorem fresh_slice_direction (U W A : Submodule K V) (hAU : A ≤ U) :
    U ⊓ (W ⊔ A) = (U ⊓ W) ⊔ A :=
  (inf_sup_assoc_of_le W hAU).symm

/-- Uniform fresh-column count. It is valid for every preceding span `A≤U`,
so it can be used after conditioning on any values of the preceding columns. -/
theorem card_fresh_slice_le [Finite K] [FiniteDimensional K V]
    (U W A : Submodule K V) (e : V) (hAU : A ≤ U) :
    Nat.card (Slice U (W ⊔ A) e) ≤
      Nat.card K ^ (finrank K ↥(U ⊓ W) + finrank K A) := by
  classical
  by_cases h : Nonempty (Slice U (W ⊔ A) e)
  · let z := Classical.choice h
    rw [card_slice_eq_pow U (W ⊔ A) e z, fresh_slice_direction U W A hAU]
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ W) A
    exact Nat.pow_le_pow_right Nat.card_pos (by omega)
  · have : IsEmpty (Slice U (W ⊔ A) e) := not_nonempty_iff.mp h
    simp

/-- Fresh column choices which produce the first nonzero intersection. -/
abbrev BadColumn (U W A : Submodule K V) (e : V) :=
  {b : V // b - e ∈ U ∧ W ⊓ (A ⊔ span K {b}) ≠ ⊥}

/-- The actual bad-column event injects into the affine slice just counted. -/
def badColumnToSlice (U W A : Submodule K V) (e : V) (hdis : Disjoint W A) :
    BadColumn U W A e → Slice U (W ⊔ A) e :=
  fun b ↦ ⟨b.val, b.property.1, new_intersection_mem_sup W A b.val hdis b.property.2⟩

theorem badColumnToSlice_injective (U W A : Submodule K V) (e : V)
    (hdis : Disjoint W A) : Function.Injective (badColumnToSlice U W A e hdis) := by
  intro x y h
  apply Subtype.ext
  simpa [badColumnToSlice] using congrArg (fun z : Slice U (W ⊔ A) e ↦ z.val) h

/-- Cardinality version of the conditional first-intersection estimate. -/
theorem card_badColumn_le [Finite K] [Finite V] [FiniteDimensional K V]
    (U W A : Submodule K V) (e : V) (hAU : A ≤ U) (hdis : Disjoint W A) :
    Nat.card (BadColumn U W A e) ≤
      Nat.card K ^ (finrank K ↥(U ⊓ W) + finrank K A) := by
  have hc := Nat.card_le_card_of_injective
    (badColumnToSlice U W A e hdis) (badColumnToSlice_injective U W A e hdis)
  exact hc.trans (card_fresh_slice_le U W A e hAU)

/-- A codimension estimate expressed as a scaled finite count. -/
theorem scaled_card_badColumn_le [Finite K] [Finite V] [FiniteDimensional K V]
    (U W A : Submodule K V) (e : V) (hAU : A ≤ U) (hdis : Disjoint W A)
    (c : ℕ) (hd : c + finrank K ↥(U ⊓ W) + finrank K A ≤ finrank K U) :
    Nat.card K ^ c * Nat.card (BadColumn U W A e) ≤ Nat.card U := by
  calc
    Nat.card K ^ c * Nat.card (BadColumn U W A e) ≤
        Nat.card K ^ c * Nat.card K ^ (finrank K ↥(U ⊓ W) + finrank K A) :=
      Nat.mul_le_mul_left _ (card_badColumn_le U W A e hAU hdis)
    _ = Nat.card K ^ (c + finrank K ↥(U ⊓ W) + finrank K A) := by
      rw [← pow_add, Nat.add_assoc]
    _ ≤ Nat.card K ^ finrank K U := Nat.pow_le_pow_right Nat.card_pos hd
    _ = Nat.card U := (Module.natCard_eq_pow_finrank (K := K) (V := U)).symm

#print axioms first_column_count
#print axioms card_badColumn_le

end UnboundedSSE.Geometry.Separation
