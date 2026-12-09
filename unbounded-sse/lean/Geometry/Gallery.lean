import Geometry.AdaptedBasis

/-! Short incidence walks give short galleries of complete flags. A gallery
step changes at most one rank; equality steps are allowed for exact padding. -/

noncomputable section
namespace UnboundedSSE.Geometry
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

def SingleRankChange (F H : DegreeDiameter.CompleteFlag K V n) : Prop :=
  ∃ r : Fin (n+1), ∀ s : Fin (n+1), s ≠ r → F s = H s

inductive Gallery : DegreeDiameter.CompleteFlag K V n →
    DegreeDiameter.CompleteFlag K V n → ℕ → Prop
  | refl (F) : Gallery F F 0
  | snoc {F H I m} : Gallery F H m → SingleRankChange H I → Gallery F I (m+1)

theorem Gallery.append {F H I : DegreeDiameter.CompleteFlag K V n} {m l : ℕ}
    (h : Gallery F H m) (g : Gallery H I l) : Gallery F I (m+l) := by
  induction g with
  | refl => simpa using h
  | snoc g hs ih => exact Gallery.snoc ih hs

theorem gallery_of_chain (F : ℕ → DegreeDiameter.CompleteFlag K V n) :
    ∀ m, (∀ j < m, SingleRankChange (F j) (F (j+1))) → Gallery (F 0) (F m) m := by
  intro m
  induction m with
  | zero => exact fun _ ↦ .refl _
  | succ m ih =>
    intro h
    exact .snoc (ih (fun j hj ↦ h j (by omega))) (h m (by omega))

variable (K : Type*) [Field K] (k : ℕ)

def SameParity (p : ℕ) (F H : FullFlag K k) : Prop :=
  ∀ r, r.val % 2 = p → F r = H r

def mixedSpace (F H : FullFlag K k) (j : ℕ) (r : Fin (2*k+2)) :
    Submodule K (Ambient K k) := if r.val ≤ 2*j then H r else F r

theorem mixedSpace_rank (F H : FullFlag K k) (j : ℕ) (r : Fin (2*k+2)) :
    finrank K (mixedSpace K k F H j r) = r.val := by
  by_cases h : r.val ≤ 2*j
  · rw [mixedSpace, if_pos h, H.finrank_space]
  · rw [mixedSpace, if_neg h, F.finrank_space]

theorem mixedSpace_step {F H : FullFlag K k} {p : ℕ} (hp : p ≤ 1)
    (h : SameParity K k p F H) (j : ℕ) (r : Fin (2*k+1)) :
    mixedSpace K k F H j r.castSucc ≤ mixedSpace K k F H j r.succ := by
  by_cases hnext : r.val+1 ≤ 2*j
  · simp only [mixedSpace, Fin.val_castSucc, Fin.val_succ,
      if_pos hnext, if_pos (show r.val ≤ 2*j by omega)]
    exact H.strictMono_space.monotone (by change r.val ≤ r.val+1; omega)
  by_cases hprev : r.val ≤ 2*j
  · have hr : r.val = 2*j := by omega
    simp only [mixedSpace, Fin.val_castSucc, Fin.val_succ, if_pos hprev, if_neg hnext]
    by_cases hp0 : p=0
    · rw [← h r.castSucc (by simp [hp0, hr])]
      exact F.strictMono_space.monotone (by change r.val ≤ r.val+1; omega)
    · have hp1 : p=1 := by omega
      rw [h r.succ (by simp [hp1, hr])]
      exact H.strictMono_space.monotone (by change r.val ≤ r.val+1; omega)
  · simp only [mixedSpace, Fin.val_castSucc, Fin.val_succ, if_neg hprev, if_neg hnext]
    exact F.strictMono_space.monotone (by change r.val ≤ r.val+1; omega)

def mixedFlag {F H : FullFlag K k} {p : ℕ} (hp : p ≤ 1)
    (h : SameParity K k p F H) (j : ℕ) : FullFlag K k where
  space := mixedSpace K k F H j
  strictMono_space := Fin.strictMono_iff_lt_succ.mpr fun r ↦
    lt_of_le_of_ne (mixedSpace_step K k hp h j r) (by
      intro heq
      have hr := congrArg (fun S : Submodule K (Ambient K k) ↦ finrank K S) heq
      rw [mixedSpace_rank, mixedSpace_rank] at hr
      simp at hr)
  finrank_space := mixedSpace_rank K k F H j
  space_zero := by simp [mixedSpace, H.space_zero]
  space_last := by
    unfold mixedSpace
    split <;> simp [F.space_last, H.space_last]

theorem mixedFlag_zero {F H : FullFlag K k} {p : ℕ} (hp : p ≤ 1)
    (h : SameParity K k p F H) : mixedFlag K k hp h 0 = F := by
  apply DegreeDiameter.CompleteFlag.ext
  intro r
  change mixedSpace K k F H 0 r = F r
  by_cases hz : r.val=0
  · have hr : r=0 := Fin.ext hz
    subst r
    simp [mixedSpace, F.space_zero, H.space_zero]
  · simp [mixedSpace, hz]

theorem mixedFlag_last {F H : FullFlag K k} {p : ℕ} (hp : p ≤ 1)
    (h : SameParity K k p F H) : mixedFlag K k hp h k = H := by
  apply DegreeDiameter.CompleteFlag.ext
  intro r
  change mixedSpace K k F H k r = H r
  by_cases hr : r.val ≤ 2*k
  · simp [mixedSpace, hr]
  · have he : r = Fin.last (2*k+1) := Fin.ext (by have := r.isLt; simp; omega)
    subst r
    simp [mixedSpace, F.space_last, H.space_last]

theorem mixedFlag_single_step {F H : FullFlag K k} {p : ℕ} (hp : p ≤ 1)
    (h : SameParity K k p F H) {j : ℕ} (hj : j < k) :
    SingleRankChange (mixedFlag K k hp h j) (mixedFlag K k hp h (j+1)) := by
  let r : Fin (2*k+2) := ⟨if p=0 then 2*j+1 else 2*j+2, by split_ifs <;> omega⟩
  refine ⟨r, ?_⟩
  intro s hsr
  change mixedSpace K k F H j s = mixedSpace K k F H (j+1) s
  by_cases hs : s.val ≤ 2*j
  · simp [mixedSpace, hs, show s.val ≤ 2*(j+1) by omega]
  by_cases hs' : s.val ≤ 2*(j+1)
  · rw [mixedSpace, if_neg hs, mixedSpace, if_pos hs']
    apply h s
    have hn : s.val ≠ r.val := by intro he; exact hsr (Fin.ext he)
    dsimp [r] at hn
    split_ifs at hn <;> omega
  · simp [mixedSpace, hs, hs']

theorem gallery_of_sameParity {F H : FullFlag K k} {p : ℕ}
    (hp : p ≤ 1) (h : SameParity K k p F H) : Gallery F H k := by
  have hg := gallery_of_chain (mixedFlag K k hp h) k
    (fun j hj ↦ mixedFlag_single_step K k hp h hj)
  rwa [mixedFlag_zero, mixedFlag_last] at hg

theorem sameParity_of_fullEven_eq {F H : FullFlag K k}
    (h : fullEven K k F = fullEven K k H) : SameParity K k 0 F H := by
  intro r hr
  by_cases hz : r.val=0
  · have he : r=0 := Fin.ext hz
    subst r
    rw [F.space_zero, H.space_zero]
  · let i : Fin k := ⟨r.val/2-1, by have := r.isLt; omega⟩
    have he := congrArg (fun P : EvenFlag K k ↦ P.subspace i) h
    have hi : (⟨2*i.val+2, by have := i.isLt; omega⟩ : Fin (2*k+2)) = r := by
      apply Fin.ext
      simp only [i]
      omega
    change F ⟨2*i.val+2, _⟩ = H ⟨2*i.val+2, _⟩ at he
    simpa only [hi] using he

theorem sameParity_of_fullOdd_eq {F H : FullFlag K k}
    (h : fullOdd K k F = fullOdd K k H) : SameParity K k 1 F H := by
  intro r hr
  by_cases ht : r.val=2*k+1
  · have he : r=Fin.last (2*k+1) := Fin.ext ht
    subst r
    rw [F.space_last, H.space_last]
  · let i : Fin k := ⟨r.val/2, by have := r.isLt; omega⟩
    have he := congrArg (fun P : OddFlag K k ↦ P.subspace i) h
    have hi : (⟨2*i.val+1, by have := i.isLt; omega⟩ : Fin (2*k+2)) = r := by
      apply Fin.ext
      simp only [i]
      omega
    change F ⟨2*i.val+1, _⟩ = H ⟨2*i.val+1, _⟩ at he
    simpa only [hi] using he

def Extends (F : FullFlag K k) : IncidenceVertex K k → Prop
  | .inl P => fullEven K k F = P
  | .inr Q => fullOdd K k F = Q

theorem gallery_of_extends_same {F H : FullFlag K k} {x : IncidenceVertex K k}
    (hF : Extends K k F x) (hH : Extends K k H x) : Gallery F H k := by
  cases x with
  | inl P =>
    exact gallery_of_sameParity K k (by omega : 0 ≤ 1)
      (sameParity_of_fullEven_eq K k (hF.trans hH.symm))
  | inr Q =>
    exact gallery_of_sameParity K k (by omega : 1 ≤ 1)
      (sameParity_of_fullOdd_eq K k (hF.trans hH.symm))

theorem incidence_edge_completion {x y : IncidenceVertex K k}
    (h : (incidenceGraph K k).Adj x y) :
    ∃ F : FullFlag K k, Extends K k F x ∧ Extends K k F y := by
  cases x with
  | inl P =>
    cases y with
    | inl R => exact False.elim h
    | inr Q => exact ⟨completePair K k h,
        fullEven_completePair K k h, fullOdd_completePair K k h⟩
  | inr Q =>
    cases y with
    | inl P => exact ⟨completePair K k h,
        fullOdd_completePair K k h, fullEven_completePair K k h⟩
    | inr R => exact False.elim h

/-- Every completion of a short-walk endpoint lies within the stated gallery
radius of any fixed completion of the starting half-flag. -/
theorem incidence_walk_gallery {x y : IncidenceVertex K k}
    (w : (incidenceGraph K k).Walk x y) {F H : FullFlag K k}
    (hF : Extends K k F x) (hH : Extends K k H y) :
    Gallery F H (k*(w.length+1)) := by
  induction w generalizing F with
  | nil => simpa using gallery_of_extends_same K k hF hH
  | @cons x z y ha w ih =>
    obtain ⟨M, hx, hz⟩ := incidence_edge_completion K k ha
    have hfirst := gallery_of_extends_same K k hF hx
    have htail := ih hz hH
    have hg := hfirst.append htail
    convert hg using 1
    simp only [SimpleGraph.Walk.length_cons]
    ring

end UnboundedSSE.Geometry

#print axioms UnboundedSSE.Geometry.incidence_walk_gallery
