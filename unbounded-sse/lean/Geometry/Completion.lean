import Geometry.Flags
import Vendor.DegreeDiameter.CommonBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Every actual even half-flag admits a complete-flag refinement. -/

noncomputable section
namespace UnboundedSSE.Geometry
open Module

variable (K : Type*) [Field K] (k : ℕ)

def evenLower (P : EvenFlag K k) (i : Fin k) : Submodule K (Ambient K k) :=
  if h : i.val = 0 then ⊥ else P.subspace ⟨i.val - 1, by omega⟩

theorem evenLower_le (P : EvenFlag K k) (i : Fin k) :
    evenLower K k P i ≤ P.subspace i := by
  unfold evenLower
  split
  · exact bot_le
  · apply P.monotone_subspace
    change i.val - 1 ≤ i.val
    omega

theorem finrank_evenLower (P : EvenFlag K k) (i : Fin k) :
    finrank K (evenLower K k P i) = 2 * i.val := by
  by_cases h : i.val = 0
  · rw [evenLower, dif_pos h]
    simp [h]
  · rw [evenLower, dif_neg h, P.finrank_subspace]
    simp only
    omega

theorem exists_oddRefinement (P : EvenFlag K k) (i : Fin k) :
    ∃ M : Submodule K (Ambient K k), evenLower K k P i ≤ M ∧
      M ≤ P.subspace i ∧ finrank K M = 2 * i.val + 1 := by
  have hlt : evenLower K k P i < P.subspace i := by
    apply lt_of_le_of_ne (evenLower_le K k P i)
    intro h
    have hr := congrArg (fun S : Submodule K (Ambient K k) ↦ finrank K S) h
    rw [finrank_evenLower, P.finrank_subspace] at hr
    omega
  obtain ⟨x, hx, hxn⟩ := SetLike.exists_of_lt hlt
  refine ⟨evenLower K k P i ⊔ Submodule.span K {x}, le_sup_left, ?_, ?_⟩
  · apply sup_le (evenLower_le K k P i)
    exact Submodule.span_le.mpr (by simpa using hx)
  · rw [Submodule.finrank_sup_span_singleton hxn, finrank_evenLower]

def oddRefinement (P : EvenFlag K k) (i : Fin k) : Submodule K (Ambient K k) :=
  Classical.choose (exists_oddRefinement K k P i)

theorem oddRefinement_spec (P : EvenFlag K k) (i : Fin k) :
    evenLower K k P i ≤ oddRefinement K k P i ∧
    oddRefinement K k P i ≤ P.subspace i ∧
    finrank K (oddRefinement K k P i) = 2 * i.val + 1 :=
  Classical.choose_spec (exists_oddRefinement K k P i)

def completedSpace (P : EvenFlag K k) (r : Fin (2*k+2)) : Submodule K (Ambient K k) :=
  if h0 : r.val = 0 then ⊥ else
  if ht : r.val = 2*k+1 then ⊤ else
  if he : r.val % 2 = 0 then P.subspace ⟨r.val / 2 - 1, by omega⟩
  else oddRefinement K k P ⟨r.val / 2, by omega⟩

theorem completedSpace_rank (P : EvenFlag K k) (r : Fin (2*k+2)) :
    finrank K (completedSpace K k P r) = r.val := by
  by_cases h0 : r.val = 0
  · rw [completedSpace, dif_pos h0]
    simp [h0]
  by_cases ht : r.val = 2*k+1
  · rw [completedSpace, dif_neg h0, dif_pos ht]
    simp [ht, Ambient]
  by_cases he : r.val % 2 = 0
  · rw [completedSpace, dif_neg h0, dif_neg ht, dif_pos he, P.finrank_subspace]
    simp only
    omega
  · rw [completedSpace, dif_neg h0, dif_neg ht, dif_neg he,
      (oddRefinement_spec K k P _).2.2]
    simp only
    omega

theorem completedSpace_step (P : EvenFlag K k) (i : Fin (2*k+1)) :
    completedSpace K k P i.castSucc ≤ completedSpace K k P i.succ := by
  by_cases h0 : i.val = 0
  · simp [completedSpace, h0]
  by_cases ht : i.val + 1 = 2*k+1
  · simp [completedSpace, ht]
  have hn : i.val ≠ 2*k+1 := by omega
  have hn0 : i.val + 1 ≠ 0 := by omega
  by_cases he : i.val % 2 = 0
  · have hne : (i.val+1)%2 ≠ 0 := by omega
    have hdiv : (i.val+1)/2 = i.val/2 := by omega
    simp only [completedSpace, Fin.val_castSucc, h0, ↓reduceDIte, hn,
      he, Fin.val_succ, hn0, ht, hne]
    have hs := (oddRefinement_spec K k P ⟨(i.val+1)/2, by omega⟩).1
    simpa [evenLower, hdiv, show i.val/2 ≠ 0 by omega] using hs
  · have hnext : (i.val+1)%2 = 0 := by omega
    have hdiv : (i.val+1)/2-1 = i.val/2 := by omega
    simp only [completedSpace, Fin.val_castSucc, h0, ↓reduceDIte, hn,
      he, Fin.val_succ, hn0, ht, hnext]
    convert (oddRefinement_spec K k P ⟨i.val/2, by omega⟩).2.1 using 1
    congr 1
    apply Fin.ext
    exact hdiv

def completeEven (P : EvenFlag K k) :
    DegreeDiameter.CompleteFlag K (Ambient K k) (2*k+1) where
  space := completedSpace K k P
  strictMono_space := Fin.strictMono_iff_lt_succ.mpr fun i ↦
    lt_of_le_of_ne (completedSpace_step K k P i) (by
      intro h
      have hr := congrArg (fun S : Submodule K (Ambient K k) ↦ finrank K S) h
      rw [completedSpace_rank, completedSpace_rank] at hr
      simp at hr)
  finrank_space := completedSpace_rank K k P
  space_zero := by simp [completedSpace]
  space_last := by simp [completedSpace]

theorem completeEven_even (P : EvenFlag K k) (i : Fin k) :
    completeEven K k P ⟨2*i.val+2, by omega⟩ = P.subspace i := by
  show completedSpace K k P ⟨2*i.val+2, by omega⟩ = P.subspace i
  simp only [completedSpace, show 2*i.val+2 ≠ 0 by omega,
    show 2*i.val+2 ≠ 2*k+1 by omega, ↓reduceDIte,
    show (2*i.val+2)%2 = 0 by omega]
  congr 1
  apply Fin.ext
  simp

end UnboundedSSE.Geometry
