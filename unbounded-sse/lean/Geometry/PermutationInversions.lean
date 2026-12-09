import Mathlib

/-!
# Inversion codes and the weighted permutation estimate

We delete the first entry of a permutation and relabel the remaining values in
increasing order. The removed value is the number of inversions beginning at
that entry. This supplies the permutation generating-function estimate used in
the short-walk endpoint count.
-/

noncomputable section
namespace UnboundedSSE.Geometry.PermutationInversions

open Equiv

def insertFirst {n : ℕ} (p : Fin (n+1)) (w : Perm (Fin n)) : Perm (Fin (n+1)) :=
  ((finSuccEquiv n).trans (Equiv.optionCongr w)).trans (finSuccEquiv' p).symm

@[simp] theorem insertFirst_zero {n : ℕ} (p : Fin (n+1)) (w : Perm (Fin n)) :
    insertFirst p w 0 = p := by
  simp [insertFirst]

@[simp] theorem insertFirst_succ {n : ℕ} (p : Fin (n+1)) (w : Perm (Fin n))
    (i : Fin n) : insertFirst p w i.succ = p.succAbove (w i) := by
  simp [insertFirst]

def removeFirst {n : ℕ} (w : Perm (Fin (n+1))) : Perm (Fin n) :=
  ((finSuccAboveEquiv (0 : Fin (n+1))).trans
    (w.subtypeEquiv (show ∀ x, x ≠ 0 ↔ w x ≠ w 0 by simp))).trans
      (finSuccAboveEquiv (w 0)).symm

theorem succAbove_removeFirst {n : ℕ} (w : Perm (Fin (n+1))) (i : Fin n) :
    (w 0).succAbove (removeFirst w i) = w i.succ := by
  have h := (finSuccAboveEquiv (w 0)).apply_symm_apply
    ((w.subtypeEquiv (show ∀ x, x ≠ 0 ↔ w x ≠ w 0 by simp))
      ((finSuccAboveEquiv (0 : Fin (n+1))) i))
  exact congrArg Subtype.val h

@[simp] theorem insert_removeFirst {n : ℕ} (w : Perm (Fin (n+1))) :
    insertFirst (w 0) (removeFirst w) = w := by
  apply Equiv.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp only [insertFirst_succ]
    exact succAbove_removeFirst w j

theorem insertFirst_injective {n : ℕ} (p : Fin (n+1)) :
    Function.Injective (insertFirst p) := by
  intro w z h
  apply Equiv.ext
  intro i
  have hi := congrArg (fun a : Perm (Fin (n+1)) => a i.succ) h
  simpa only [insertFirst_succ, Fin.succAbove_right_inj] using hi

@[simp] theorem remove_insertFirst {n : ℕ} (p : Fin (n+1)) (w : Perm (Fin n)) :
    removeFirst (insertFirst p w) = w := by
  apply insertFirst_injective p
  simpa using insert_removeFirst (insertFirst p w)

def orderedDecomposition (n : ℕ) : Perm (Fin (n+1)) ≃ Fin (n+1) × Perm (Fin n) where
  toFun w := (w 0, removeFirst w)
  invFun x := insertFirst x.1 x.2
  left_inv := insert_removeFirst
  right_inv x := by rcases x with ⟨p,w⟩; simp

/-- Number of inversions, obtained by order-preserving deletion of the first entry. -/
def inversions : {n : ℕ} → Perm (Fin n) → ℕ
  | 0, _ => 0
  | _n+1, w => (w 0).val + inversions (removeFirst w)

/-- Number of noninversions, equivalently the deficit from the maximum inversion count. -/
def deficit : {n : ℕ} → Perm (Fin n) → ℕ
  | 0, _ => 0
  | n+1, w => (n - (w 0).val) + deficit (removeFirst w)

@[simp] theorem inversions_insertFirst {n : ℕ} (p : Fin (n+1)) (w : Perm (Fin n)) :
    inversions (insertFirst p w) = p.val + inversions w := by
  simp [inversions]

@[simp] theorem deficit_insertFirst {n : ℕ} (p : Fin (n+1)) (w : Perm (Fin n)) :
    deficit (insertFirst p w) = n - p.val + deficit w := by
  simp [deficit]

theorem inversions_add_deficit {n : ℕ} (w : Perm (Fin n)) :
    inversions w + deficit w = ∑ i : Fin n, i.val := by
  induction n with
  | zero => simp [inversions, deficit]
  | succ n ih =>
    simp only [inversions, deficit, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have h := ih (removeFirst w)
    have hp := (w 0).isLt
    omega

theorem deficit_eq_max_sub_inversions {n : ℕ} (w : Perm (Fin n)) :
    deficit w = n * (n-1) / 2 - inversions w := by
  have h := inversions_add_deficit w
  have hh : (∑ i : Fin n, i.val) = n * (n-1)/2 := by
    simpa only [Finset.sum_range] using Finset.sum_range_id n
  rw [hh] at h
  omega

theorem half_geometric_sum (n : ℕ) :
    (∑ i : Fin n, (1/2 : ℚ)^i.val) = 2 * (1 - (1/2 : ℚ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, Fin.val_succ, pow_succ]
    rw [← Finset.sum_mul, ih]
    ring

theorem half_geometric_sum_le_two (n : ℕ) :
    (∑ i : Fin n, (1/2 : ℚ)^i.val) ≤ 2 := by
  rw [half_geometric_sum]
  have hp : (0 : ℚ) ≤ (1/2 : ℚ)^n := by positivity
  linarith

theorem sum_half_deficit_step (n : ℕ) :
    (∑ w : Perm (Fin (n+1)), (1/2 : ℚ)^deficit w) =
      (∑ i : Fin (n+1), (1/2 : ℚ)^i.val) *
        ∑ w : Perm (Fin n), (1/2 : ℚ)^deficit w := by
  have he := (orderedDecomposition n).symm.sum_comp
    (fun w : Perm (Fin (n+1)) => (1/2 : ℚ)^deficit w)
  have hr : (∑ p : Fin (n+1), (1/2 : ℚ)^(n-p.val)) =
      ∑ p : Fin (n+1), (1/2 : ℚ)^p.val := by
    simpa [Fin.revPerm, Fin.val_rev] using
      Equiv.sum_comp (Fin.revPerm : Perm (Fin (n+1)))
        (fun p : Fin (n+1) => (1/2 : ℚ)^p.val)
  calc
    (∑ w : Perm (Fin (n+1)), (1/2 : ℚ)^deficit w) =
        ∑ z : Fin (n+1) × Perm (Fin n),
          (1/2 : ℚ)^deficit (insertFirst z.1 z.2) := he.symm
    _ = (∑ p : Fin (n+1), (1/2 : ℚ)^(n-p.val)) *
        ∑ w : Perm (Fin n), (1/2 : ℚ)^deficit w := by
      simp only [Fintype.sum_prod_type, deficit_insertFirst, pow_add]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      exact (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [hr]

/-- The weighted inversion-deficit sum over actual permutations is at most `2^n`. -/
theorem sum_half_deficit_le (n : ℕ) :
    (∑ w : Perm (Fin n), (1/2 : ℚ)^deficit w) ≤ 2^n := by
  induction n with
  | zero => simp [deficit]
  | succ n ih =>
    rw [sum_half_deficit_step, pow_succ]
    have hg := half_geometric_sum_le_two (n+1)
    have hn : (0 : ℚ) ≤ ∑ w : Perm (Fin n), (1/2 : ℚ)^deficit w :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have h := mul_le_mul hg ih hn (by norm_num : (0 : ℚ) ≤ 2)
    nlinarith

/-- The usual count of inverted pairs of positions. -/
def pairInversions {n : ℕ} (w : Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ w j < w i then 1 else 0

theorem sum_indicator_lt {n : ℕ} (p : Fin n) :
    (∑ j : Fin n, if j < p then (1 : ℕ) else 0) = p.val := by
  simp only [← Finset.sum_filter]
  have h : (Finset.univ.filter (fun j : Fin n => j < p)) = Finset.Iio p := by
    ext j
    simp
  rw [h]
  simp

theorem first_inversion_row {n : ℕ} (w : Perm (Fin (n+1))) :
    (∑ j : Fin (n+1), if (0 : Fin (n+1)) < j ∧ w j < w 0 then (1 : ℕ) else 0) =
      (w 0).val := by
  have hpred (j : Fin (n+1)) : (0 < j ∧ w j < w 0) ↔ w j < w 0 := by
    constructor
    · exact And.right
    · intro h
      refine ⟨?_, h⟩
      have hj : j ≠ 0 := by intro e; subst j; exact (lt_irrefl _ h)
      exact Fin.pos_iff_ne_zero.mpr hj
  simp_rw [hpred]
  rw [Equiv.sum_comp w (fun y => if y < w 0 then (1 : ℕ) else 0)]
  exact sum_indicator_lt (w 0)

theorem pairInversions_step {n : ℕ} (w : Perm (Fin (n+1))) :
    pairInversions w = (w 0).val + pairInversions (removeFirst w) := by
  unfold pairInversions
  rw [Fin.sum_univ_succ, first_inversion_row]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  have hz : ¬ i.succ < (0 : Fin (n+1)) := not_lt_of_ge (Fin.zero_le _)
  simp only [hz, false_and, ↓reduceIte, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  have hcomp : w j.succ < w i.succ ↔ removeFirst w j < removeFirst w i := by
    rw [← succAbove_removeFirst w j, ← succAbove_removeFirst w i]
    exact Fin.succAbove_lt_succAbove_iff
  simp only [Fin.succ_lt_succ_iff, hcomp]

/-- The recursive inversion code agrees with the ordinary inverted-pair count. -/
theorem inversions_eq_pairInversions {n : ℕ} (w : Perm (Fin n)) :
    inversions w = pairInversions w := by
  induction n with
  | zero => simp [inversions, pairInversions]
  | succ n ih =>
    rw [pairInversions_step]
    simp only [inversions]
    rw [ih]

/-- The ordinary count of noninverted pairs of positions. -/
def pairNoninversions {n : ℕ} (w : Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ w i < w j then 1 else 0

theorem pairInversions_add_pairNoninversions {n : ℕ} (w : Perm (Fin n)) :
    pairInversions w + pairNoninversions w = ∑ i : Fin n, i.val := by
  have hp (i j : Fin n) :
      (if i < j ∧ w j < w i then (1 : ℕ) else 0) +
      (if i < j ∧ w i < w j then (1 : ℕ) else 0) = if i < j then 1 else 0 := by
    by_cases hij : i < j
    · have hn : w i ≠ w j := fun h => (ne_of_lt hij) (w.injective h)
      rcases lt_or_gt_of_ne hn with h | h <;> simp [hij,h,not_lt_of_ge (le_of_lt h)]
    · simp [hij]
  unfold pairInversions pairNoninversions
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, hp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact sum_indicator_lt j

theorem deficit_eq_pairNoninversions {n : ℕ} (w : Perm (Fin n)) :
    deficit w = pairNoninversions w := by
  have h := inversions_add_deficit w
  have h' := pairInversions_add_pairNoninversions w
  rw [inversions_eq_pairInversions] at h
  omega

#print axioms sum_half_deficit_le
#print axioms inversions_eq_pairInversions

end UnboundedSSE.Geometry.PermutationInversions
