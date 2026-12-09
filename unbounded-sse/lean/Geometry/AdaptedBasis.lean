import Geometry.Routing
import Geometry.Witnesses

/-! Every actual interleaving pair has an adapted ordered basis. -/
noncomputable section
namespace UnboundedSSE.Geometry
open Module

variable (K : Type*) [Field K] (k : ℕ)

def pairSpace (P : EvenFlag K k) (Q : OddFlag K k) (r : Fin (2*k+2)) :
    Submodule K (Ambient K k) :=
  if h0 : r.val = 0 then ⊥ else
  if ht : r.val = 2*k+1 then ⊤ else
  if he : r.val % 2 = 0 then P.subspace ⟨r.val/2-1, by omega⟩
  else Q.subspace ⟨r.val/2, by omega⟩

theorem pairSpace_rank (P : EvenFlag K k) (Q : OddFlag K k) (r : Fin (2*k+2)) :
    finrank K (pairSpace K k P Q r) = r.val := by
  by_cases h0 : r.val = 0
  · rw [pairSpace, dif_pos h0]
    simp [h0]
  by_cases ht : r.val = 2*k+1
  · rw [pairSpace, dif_neg h0, dif_pos ht]
    simp [ht, Ambient]
  by_cases he : r.val%2=0
  · rw [pairSpace, dif_neg h0, dif_neg ht, dif_pos he, P.finrank_subspace]
    simp only
    omega
  · rw [pairSpace, dif_neg h0, dif_neg ht, dif_neg he, Q.finrank_subspace]
    simp only
    omega

theorem pairSpace_step {P : EvenFlag K k} {Q : OddFlag K k}
    (h : Compatible K k P Q) (i : Fin (2*k+1)) :
    pairSpace K k P Q i.castSucc ≤ pairSpace K k P Q i.succ := by
  by_cases h0 : i.val=0
  · simp [pairSpace, h0]
  by_cases ht : i.val+1=2*k+1
  · simp [pairSpace, ht]
  have hn : i.val ≠ 2*k+1 := by omega
  have hn0 : i.val+1 ≠ 0 := by omega
  by_cases he : i.val%2=0
  · have hne : (i.val+1)%2 ≠ 0 := by omega
    simp only [pairSpace, Fin.val_castSucc, h0, ↓reduceDIte, hn,
      he, Fin.val_succ, hn0, ht, hne]
    apply h.2
    change i.val/2-1 < (i.val+1)/2
    omega
  · have hnext : (i.val+1)%2=0 := by omega
    have hdiv : (i.val+1)/2-1 = i.val/2 := by omega
    simp only [pairSpace, Fin.val_castSucc, h0, ↓reduceDIte, hn,
      he, Fin.val_succ, hn0, ht, hnext]
    convert h.1 ⟨i.val/2, by omega⟩ using 1
    congr 1
    apply Fin.ext
    exact hdiv

def completePair {P : EvenFlag K k} {Q : OddFlag K k}
    (h : Compatible K k P Q) : FullFlag K k where
  space := pairSpace K k P Q
  strictMono_space := Fin.strictMono_iff_lt_succ.mpr fun i ↦
    lt_of_le_of_ne (pairSpace_step K k h i) (by
      intro heq
      have hr := congrArg (fun S : Submodule K (Ambient K k) ↦ finrank K S) heq
      rw [pairSpace_rank, pairSpace_rank] at hr
      simp at hr)
  finrank_space := pairSpace_rank K k P Q
  space_zero := by simp [pairSpace]
  space_last := by simp [pairSpace]

@[simp] theorem fullEven_completePair {P : EvenFlag K k} {Q : OddFlag K k}
    (h : Compatible K k P Q) : fullEven K k (completePair K k h) = P := by
  apply HalfFlag.ext K k
  intro i
  change pairSpace K k P Q ⟨2*i.val+2, by omega⟩ = P.subspace i
  simp only [pairSpace, show 2*i.val+2 ≠ 0 by omega,
    show 2*i.val+2 ≠ 2*k+1 by omega, ↓reduceDIte,
    show (2*i.val+2)%2=0 by omega]
  congr 1
  apply Fin.ext
  change (2*i.val+2)/2-1 = i.val
  omega

@[simp] theorem fullOdd_completePair {P : EvenFlag K k} {Q : OddFlag K k}
    (h : Compatible K k P Q) : fullOdd K k (completePair K k h) = Q := by
  apply HalfFlag.ext K k
  intro i
  change pairSpace K k P Q ⟨2*i.val+1, by omega⟩ = Q.subspace i
  simp only [pairSpace, show 2*i.val+1 ≠ 0 by omega,
    show 2*i.val+1 ≠ 2*k+1 by omega, ↓reduceDIte,
    show (2*i.val+1)%2 ≠ 0 by omega]
  congr 1
  apply Fin.ext
  change (2*i.val+1)/2 = i.val
  omega

@[simp] theorem fullEven_ofBasis (b : Basis (Fin (2*k+1)) K (Ambient K k)) :
    fullEven K k (DegreeDiameter.CompleteFlag.ofBasis b) = basisEven K k b := rfl

@[simp] theorem fullOdd_ofBasis (b : Basis (Fin (2*k+1)) K (Ambient K k)) :
    fullOdd K k (DegreeDiameter.CompleteFlag.ofBasis b) = basisOdd K k b := rfl

/-- No adapted-basis assumption is needed for an arbitrary interleaving pair. -/
theorem compatible_exists_adapted_basis {P : EvenFlag K k} {Q : OddFlag K k}
    (h : Compatible K k P Q) :
    ∃ b : Basis (Fin (2*k+1)) K (Ambient K k),
      basisEven K k b = P ∧ basisOdd K k b = Q := by
  let F := completePair K k h
  obtain ⟨b, π, hF, _⟩ := DegreeDiameter.common_apartment K (Ambient K k) F F
  refine ⟨b, ?_, ?_⟩
  · rw [← fullEven_ofBasis, ← hF]
    exact fullEven_completePair K k h
  · rw [← fullOdd_ofBasis, ← hF]
    exact fullOdd_completePair K k h

end UnboundedSSE.Geometry

#print axioms UnboundedSSE.Geometry.compatible_exists_adapted_basis
