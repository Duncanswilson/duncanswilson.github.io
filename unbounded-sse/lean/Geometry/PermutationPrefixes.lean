import Geometry.PermutationSteps
import Vendor.DegreeDiameter.CommonBasis

namespace UnboundedSSE.Geometry.PermutationInversions
open Equiv DegreeDiameter

theorem mem_prefix_iff {n : ℕ} (w : Perm (Fin n)) (r : Fin (n+1)) (x : Fin n) :
    x ∈ PrefixSet w r ↔ (w.symm x).val < r.val := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    change j.val < r.val at hj
    simpa only [Equiv.symm_apply_apply] using hj
  · intro h
    exact ⟨w.symm x, h, w.apply_symm_apply x⟩

theorem entry_eq_of_prefix_eq {n : ℕ} (w z : Perm (Fin n)) (i : Fin n)
    (h0 : PrefixSet w i.castSucc = PrefixSet z i.castSucc)
    (h1 : PrefixSet w i.succ = PrefixSet z i.succ) : w i = z i := by
  have hlo : ¬ (z.symm (w i)).val < i.val := by
    have hh : w i ∉ PrefixSet w i.castSucc := by simp [mem_prefix_iff]
    rw [h0] at hh
    simpa only [mem_prefix_iff, Fin.val_castSucc] using hh
  have hhi : (z.symm (w i)).val < i.val + 1 := by
    have hh : w i ∈ PrefixSet w i.succ := by simp [mem_prefix_iff]
    rw [h1] at hh
    simpa only [mem_prefix_iff, Fin.val_succ] using hh
  have heq : z.symm (w i) = i := Fin.ext (by omega)
  have hh := congrArg z heq
  simpa using hh

/-- If only one prefix set may change, only the two neighboring entries can
change, and they can only be interchanged. -/
theorem eq_or_adjacent_swap_of_prefixes {n : ℕ} (w z : Perm (Fin n))
    (a b : Fin n) (hab : b.val = a.val + 1)
    (h : ∀ r : Fin (n+1), r.val ≠ b.val → PrefixSet w r = PrefixSet z r) :
    z = w ∨ z = w * Equiv.swap a b := by
  classical
  have hab' : a ≠ b := by intro e; have := congrArg Fin.val e; omega
  have hout : ∀ i : Fin n, i ≠ a → i ≠ b → z i = w i := by
    intro i hia hib
    apply (entry_eq_of_prefix_eq w z i ?_ ?_).symm
    · apply h
      intro he
      exact hib (Fin.ext he)
    · apply h
      intro he
      have he' : i.val + 1 = b.val := he
      exact hia (Fin.ext (by omega))
  have htwo : ∀ i : Fin n, (i = a ∨ i = b) → z i = w a ∨ z i = w b := by
    intro i hi
    have hlow : a.val ≤ (w.symm (z i)).val := by
      have hn : z i ∉ PrefixSet z a.castSucc := by
        rw [mem_prefix_iff]
        simp only [Equiv.symm_apply_apply, Fin.val_castSucc]
        rcases hi with rfl | rfl <;> omega
      have he : PrefixSet w a.castSucc = PrefixSet z a.castSucc := h _ (by simp only [Fin.val_castSucc]; omega)
      rw [← he, mem_prefix_iff] at hn
      exact Nat.le_of_not_lt hn
    have hhigh : (w.symm (z i)).val < b.val + 1 := by
      have hy : z i ∈ PrefixSet z b.succ := by
        rw [mem_prefix_iff]
        simp only [Equiv.symm_apply_apply, Fin.val_succ]
        rcases hi with rfl | rfl <;> omega
      have he : PrefixSet w b.succ = PrefixSet z b.succ := h _ (by simp)
      rw [← he, mem_prefix_iff] at hy
      exact hy
    have he : w.symm (z i) = a ∨ w.symm (z i) = b := by
      have hv : (w.symm (z i)).val = a.val ∨ (w.symm (z i)).val = b.val := by omega
      exact hv.imp Fin.ext Fin.ext
    rcases he with he | he
    · left; have hh := congrArg w he; simpa using hh
    · right; have hh := congrArg w he; simpa using hh
  rcases htwo a (Or.inl rfl) with ha | ha
  · left
    apply Equiv.ext
    intro i
    by_cases hia : i = a
    · simpa [hia] using ha
    by_cases hib : i = b
    · subst i
      rcases htwo b (Or.inr rfl) with hb | hb
      · have heq : z a = z b := ha.trans hb.symm
        exact False.elim (hab' (z.injective heq))
      · exact hb
    · exact hout i hia hib
  · right
    have hb : z b = w a := by
      rcases htwo b (Or.inr rfl) with hb | hb
      · exact hb
      · have heq : z a = z b := ha.trans hb.symm
        exact False.elim (hab' (z.injective heq))
    apply Equiv.ext
    intro i
    by_cases hia : i = a
    · subst i; simpa using ha
    by_cases hib : i = b
    · subst i; simpa using hb
    · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib] using hout i hia hib

end UnboundedSSE.Geometry.PermutationInversions
