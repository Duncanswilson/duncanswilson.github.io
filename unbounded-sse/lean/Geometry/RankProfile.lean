import Geometry.Witnesses

/-!
# Pivot ranks of a subspace relative to a basis flag

The dimension of `W ∩ F_j` is monotone and bounded by `dim W`. At a pivot it
strictly increases. Distinct pivots therefore have distinct positive labels
at most `dim W`, allowing first-intersection events to be charged to distinct
terms of a geometric series.
-/

noncomputable section
namespace UnboundedSSE.Geometry

open Module Submodule

variable (K : Type*) [Field K] (k : ℕ)

/-- Dimension of the part of `W` lying below rank `j` of the basis flag. -/
def rankProfile (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (W : Submodule K (Ambient K k)) (j : ℕ) : ℕ :=
  finrank K ↥(W ⊓ basisPrefix K k b j)

theorem rankProfile_monotone (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (W : Submodule K (Ambient K k)) : Monotone (rankProfile K k b W) := by
  intro i j hij
  apply Submodule.finrank_mono
  exact inf_le_inf_left W (basisPrefix_mono K k b hij)

theorem rankProfile_le (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (W : Submodule K (Ambient K k)) (j : ℕ) :
    rankProfile K k b W j ≤ finrank K W :=
  Submodule.finrank_mono inf_le_left

@[simp]
theorem rankProfile_zero (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (W : Submodule K (Ambient K k)) : rankProfile K k b W 0 = 0 := by
  simp [rankProfile]

/-- A zero-based coordinate index where the rank profile strictly increases. -/
def IsPivot (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (W : Submodule K (Ambient K k)) (j : Fin (2*k+1)) : Prop :=
  rankProfile K k b W j.val < rankProfile K k b W (j.val + 1)

abbrev Pivot (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (W : Submodule K (Ambient K k)) := {j : Fin (2*k+1) // IsPivot K k b W j}

/-- The positive label used to charge a pivot to one of `1,...,dim W`. -/
def pivotLabel (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (W : Submodule K (Ambient K k)) (j : Pivot K k b W) : ℕ :=
  rankProfile K k b W j.val.val + 1

theorem pivotLabel_pos (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (W : Submodule K (Ambient K k)) (j : Pivot K k b W) :
    0 < pivotLabel K k b W j := by
  unfold pivotLabel
  omega

theorem pivotLabel_le (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (W : Submodule K (Ambient K k)) (j : Pivot K k b W) :
    pivotLabel K k b W j ≤ finrank K W := by
  have hp := j.property
  have hb := rankProfile_le K k b W (j.val.val + 1)
  unfold IsPivot at hp
  unfold pivotLabel
  omega

theorem pivotLabel_strictMono (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (W : Submodule K (Ambient K k)) : StrictMono (pivotLabel K k b W) := by
  intro i j hij
  have hval : i.val.val < j.val.val := hij
  have hm := rankProfile_monotone K k b W (show i.val.val + 1 ≤ j.val.val by omega)
  have hi := i.property
  unfold IsPivot at hi
  unfold pivotLabel
  omega

theorem pivotLabel_injective (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (W : Submodule K (Ambient K k)) : Function.Injective (pivotLabel K k b W) :=
  (pivotLabel_strictMono K k b W).injective

/-- A finite index form of the pivot labeling, useful for finite sums. -/
def pivotIndex (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (W : Submodule K (Ambient K k)) (j : Pivot K k b W) : Fin (finrank K W) :=
  ⟨rankProfile K k b W j.val.val, by
    have h := pivotLabel_le K k b W j
    unfold pivotLabel at h
    omega⟩

theorem pivotIndex_injective (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (W : Submodule K (Ambient K k)) : Function.Injective (pivotIndex K k b W) := by
  intro i j hij
  apply pivotLabel_injective K k b W
  have hval := congrArg Fin.val hij
  change rankProfile K k b W i.val.val = rankProfile K k b W j.val.val at hval
  exact congrArg (fun n : ℕ => n + 1) hval

/-- If a new vector has leading coordinate `j` and belongs to `W + A`, with
the old span `A` below that coordinate, then `W` itself has a new direction at
coordinate `j`. -/
theorem first_intersection_forces_subspace_increase
    (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (W A : Submodule K (Ambient K k)) (j : ℕ) (x : Ambient K k)
    (hA : A ≤ basisPrefix K k b j)
    (hxnext : x ∈ basisPrefix K k b (j + 1))
    (hxold : x ∉ basisPrefix K k b j)
    (hxsum : x ∈ W ⊔ A) :
    W ⊓ basisPrefix K k b j < W ⊓ basisPrefix K k b (j + 1) := by
  have hprefix := basisPrefix_mono K k b (show j ≤ j + 1 by omega)
  refine lt_of_le_of_ne (inf_le_inf_left W hprefix) ?_
  intro heq
  obtain ⟨w, hw, a, ha, hsum⟩ := Submodule.mem_sup.mp hxsum
  have haold : a ∈ basisPrefix K k b j := hA ha
  have hanext : a ∈ basisPrefix K k b (j + 1) := hprefix haold
  have hwexpr : w = x - a := (eq_sub_iff_add_eq).2 hsum
  have hwnext : w ∈ basisPrefix K k b (j + 1) := by
    rw [hwexpr]
    exact Submodule.sub_mem _ hxnext hanext
  have hwcap : w ∈ W ⊓ basisPrefix K k b (j + 1) := ⟨hw, hwnext⟩
  rw [← heq] at hwcap
  apply hxold
  rw [← hsum]
  exact Submodule.add_mem _ hwcap.2 haold

theorem first_intersection_forces_pivot
    (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (W A : Submodule K (Ambient K k)) (j : Fin (2*k+1)) (x : Ambient K k)
    (hA : A ≤ basisPrefix K k b j.val)
    (hxnext : x ∈ basisPrefix K k b (j.val + 1))
    (hxold : x ∉ basisPrefix K k b j.val)
    (hxsum : x ∈ W ⊔ A) : IsPivot K k b W j := by
  exact Submodule.finrank_lt_finrank_of_lt
    (first_intersection_forces_subspace_increase K k b W A j.val x hA hxnext hxold hxsum)

end UnboundedSSE.Geometry

#print axioms UnboundedSSE.Geometry.pivotIndex_injective
#print axioms UnboundedSSE.Geometry.first_intersection_forces_pivot
