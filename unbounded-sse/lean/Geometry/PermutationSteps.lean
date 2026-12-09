import Geometry.PermutationInversions

namespace UnboundedSSE.Geometry.PermutationInversions
open Equiv

theorem adjacent_swap_order {n : ℕ} {a b i j : Fin n}
    (hab : b.val = a.val + 1)
    (h : Equiv.swap a b i < Equiv.swap a b j) :
    i < j ∨ (i = b ∧ j = a) := by
  by_cases hia : i = a <;> by_cases hib : i = b <;>
    by_cases hja : j = a <;> by_cases hjb : j = b <;>
    simp_all [Equiv.swap_apply_def, Fin.lt_def, -Fin.val_fin_lt] <;> omega

theorem sum_pair_reindex {n : ℕ} (e : Perm (Fin n)) (f : Fin n → Fin n → ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, f (e i) (e j)) =
      ∑ i : Fin n, ∑ j : Fin n, f i j := by
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, f (e i) j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp e (f (e i))
    _ = _ := Equiv.sum_comp e (fun i => ∑ j : Fin n, f i j)

/-- A swap of adjacent positions creates at most one inversion. -/
theorem inversions_adjacent_swap_le {n : ℕ} (w : Perm (Fin n))
    (a b : Fin n) (hab : b.val = a.val + 1) :
    inversions (w * Equiv.swap a b) ≤ inversions w + 1 := by
  classical
  rw [inversions_eq_pairInversions, inversions_eq_pairInversions]
  let σ := Equiv.swap a b
  have he : pairInversions (w * σ) =
      ∑ i : Fin n, ∑ j : Fin n,
        if σ i < σ j ∧ w j < w i then 1 else 0 := by
    have h := sum_pair_reindex σ
      (fun i j => if i < j ∧ (w * σ) j < (w * σ) i then 1 else 0)
    simpa [pairInversions, σ, Equiv.Perm.mul_apply] using h.symm
  rw [he]
  have hp : ∀ i j : Fin n,
      (if σ i < σ j ∧ w j < w i then 1 else 0) ≤
        (if i < j ∧ w j < w i then 1 else 0) +
          (if i = b ∧ j = a then 1 else 0) := by
    intro i j
    by_cases h : σ i < σ j ∧ w j < w i
    · have ho := adjacent_swap_order hab h.1
      rcases ho with ho | ho
      · rw [if_pos h, if_pos ⟨ho, h.2⟩]
        omega
      · rw [if_pos h, if_pos ho]
        omega
    · simp [h]
  have hs : (∑ i : Fin n, ∑ j : Fin n,
      if σ i < σ j ∧ w j < w i then 1 else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n,
        ((if i < j ∧ w j < w i then 1 else 0) +
          (if i = b ∧ j = a then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.sum_le_sum (fun j _ => hp i j)
  have hc : (∑ i : Fin n, ∑ j : Fin n, if i = b ∧ j = a then (1 : ℕ) else 0) = 1 := by
    calc
      _ = ∑ i : Fin n, if i = b then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = b <;> simp [h]
      _ = 1 := by simp
  simpa only [Finset.sum_add_distrib, hc, pairInversions] using hs

end UnboundedSSE.Geometry.PermutationInversions

#print axioms UnboundedSSE.Geometry.PermutationInversions.inversions_adjacent_swap_le
