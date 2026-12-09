import Geometry.RankProfile
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Summing the first-intersection charges at the pivots

The pivot labels proved in `RankProfile` inject into `1,...,dim W`. Thus the
sum of the inverse powers charged to the exposed pivots is at most `1/(q-1)`.
These are exact finite sums over rationals; no limiting probability argument
or additional geometric hypothesis is used.
-/

noncomputable section
namespace UnboundedSSE.Geometry

open Module

/-- The finite geometric tail with exponents `r,...,1`. -/
theorem sum_reverse_powers_le {x : ℚ} (hx : 0 ≤ x) (hx1 : x < 1) (r : ℕ) :
    (∑ i : Fin r, x ^ (r - i.val)) ≤ x / (1 - x) := by
  have hrev : (∑ i : Fin r, x ^ (r - i.val)) =
      ∑ i : Fin r, x ^ (i.val + 1) := by
    calc
      (∑ i : Fin r, x ^ (r - i.val)) = ∑ i : Fin r, x ^ (r - i.rev.val) :=
        (Equiv.sum_comp (Fin.revPerm (n := r)) (fun i : Fin r => x ^ (r - i.val))).symm
      _ = ∑ i : Fin r, x ^ (i.val + 1) := by
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        simp only [Fin.val_rev]
        have := i.isLt
        omega
  rw [hrev, Fin.sum_univ_eq_sum_range (fun n => x ^ (n + 1)) r]
  have h := geom_sum_Ico_le_of_lt_one (K := ℚ) (x := x) (m := 1) (n := r + 1) hx hx1
  simpa [Finset.sum_Ico_eq_sum_range, Nat.add_comm] using h

/-- Any injectively selected subset of these nonnegative geometric terms obeys
the same bound. -/
theorem sum_injective_reverse_powers_le {α : Type*} [Fintype α]
    {r : ℕ} (f : α → Fin r) (hf : Function.Injective f)
    {x : ℚ} (hx : 0 ≤ x) (hx1 : x < 1) :
    (∑ i : α, x ^ (r - (f i).val)) ≤ x / (1 - x) := by
  classical
  calc
    (∑ i : α, x ^ (r - (f i).val)) =
        ∑ j ∈ Finset.univ.image f, x ^ (r - j.val) := by
      symm
      apply Finset.sum_image
      intro a _ b _ hab
      exact hf hab
    _ ≤ ∑ j : Fin r, x ^ (r - j.val) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro j _ _
      exact pow_nonneg hx _
    _ ≤ x / (1 - x) := sum_reverse_powers_le hx hx1 r

variable (K : Type*) [Field K] (k : ℕ)

instance fintypePivot (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (W : Submodule K (Ambient K k)) : Fintype (Pivot K k b W) :=
  Fintype.ofFinite _

/-- The exact geometric-series estimate used after charging first-intersection
events to the actual pivots of a subspace. -/
theorem pivot_sum_le (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (W : Submodule K (Ambient K k)) {q : ℕ} (hq : 2 ≤ q) :
    (∑ j : Pivot K k b W,
      (1 / (q : ℚ)) ^ (finrank K W - rankProfile K k b W j.val.val)) ≤
      1 / ((q : ℚ) - 1) := by
  have hq' : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by omega)
  have hqpos : (0 : ℚ) < q := by linarith
  have hx : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  have hx1 : (1 : ℚ) / (q : ℚ) < 1 := (div_lt_one hqpos).2 hq'
  have h := sum_injective_reverse_powers_le (pivotIndex K k b W)
    (pivotIndex_injective K k b W) hx hx1
  have heq : ((1 : ℚ) / q) / (1 - 1 / q) = 1 / ((q : ℚ) - 1) := by
    have hqn : (q : ℚ) ≠ 0 := ne_of_gt hqpos
    have hqmn : (q : ℚ) - 1 ≠ 0 := by linarith
    field_simp
  rw [heq] at h
  exact h

end UnboundedSSE.Geometry

#print axioms UnboundedSSE.Geometry.pivot_sum_le
