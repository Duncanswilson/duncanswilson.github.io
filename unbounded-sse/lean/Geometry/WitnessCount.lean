import Mathlib

/-!
# Entries allowed in the witness stabilizer

The witness coordinate subspaces have index sets
`C_h = {2h} ∪ {2h+2,...,2k}` in zero-based coordinates.
This file counts the strict upper-triangular entries which preserve every C_h.
-/

noncomputable section

namespace UnboundedSSE.Geometry.WitnessCount

def InWitnessSet (k : ℕ) (h : Fin k) (j : Fin (2*k+1)) : Prop :=
  j.val = 2*h.val ∨ 2*h.val+2 ≤ j.val

def Permitted (k : ℕ) (i j : Fin (2*k+1)) : Prop :=
  i < j ∧ ∀ h : Fin k, InWitnessSet k h j → InWitnessSet k h i

instance (k : ℕ) (i j : Fin (2*k+1)) : Decidable (Permitted k i j) :=
  inferInstanceAs (Decidable (i < j ∧ ∀ h : Fin k,
    (j.val = 2*h.val ∨ 2*h.val+2 ≤ j.val) →
    (i.val = 2*h.val ∨ 2*h.val+2 ≤ i.val)))

theorem permitted_row_even {k : ℕ} {i j : Fin (2*k+1)}
    (h : Permitted k i j) : i.val % 2 = 0 := by
  have hij : i.val < j.val := h.1
  have hik : i.val / 2 < k := by omega
  have hh := h.2 ⟨i.val / 2, hik⟩
  unfold InWitnessSet at hh
  simp only at hh
  by_contra hi
  have hj : j.val = 2*(i.val/2) ∨ 2*(i.val/2)+2 ≤ j.val := by omega
  have := hh hj
  omega

theorem permitted_iff {k : ℕ} (i j : Fin (2*k+1)) :
    Permitted k i j ↔
      i.val % 2 = 0 ∧
      (j.val = i.val+1 ∨ j.val = i.val+3 ∨
        (j.val = 2*k ∧ i.val+2 = 2*k)) := by
  constructor
  · intro h
    have hi := permitted_row_even h
    refine ⟨hi, ?_⟩
    have hij : i.val < j.val := h.1
    by_cases hlast : i.val+2 = 2*k
    · omega
    · have hn : i.val/2+1 < k := by omega
      have hh := h.2 ⟨i.val/2+1, hn⟩
      unfold InWitnessSet at hh
      simp only at hh
      have hnot : ¬(j.val = 2*(i.val/2+1) ∨ 2*(i.val/2+1)+2 ≤ j.val) := by
        intro hj
        have := hh hj
        omega
      omega
  · rintro ⟨hi, hj⟩
    constructor
    · change i.val < j.val
      rcases hj with hj | hj | ⟨hj, hl⟩ <;> omega
    · intro h hh
      unfold InWitnessSet at hh ⊢
      rcases hj with hj | hj | ⟨hj, hl⟩ <;> omega

/-- Two allowed columns for each even row: its immediate successor and the
next odd column, with the latter replaced by the final column at the boundary. -/
def permittedPair (k : ℕ) (x : Fin k × Bool) : Fin (2*k+1) × Fin (2*k+1) :=
  (⟨2*x.1.val, by omega⟩,
    if x.2 then ⟨min (2*x.1.val+3) (2*k), by omega⟩
    else ⟨2*x.1.val+1, by omega⟩)

theorem permittedPair_mem (k : ℕ) (x : Fin k × Bool) :
    Permitted k (permittedPair k x).1 (permittedPair k x).2 := by
  apply (permitted_iff _ _).2
  rcases x with ⟨i,b⟩
  cases b <;> simp only [permittedPair, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨by omega, Or.inl trivial⟩
  · refine ⟨by omega, ?_⟩
    by_cases hi : i.val+1 = k
    · right; right; constructor <;> omega
    · right; left; omega

theorem permittedPair_injective (k : ℕ) : Function.Injective (permittedPair k) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have hi : i = j := by
    have := congrArg (fun p : Fin (2*k+1) × Fin (2*k+1) ↦ p.1.val) h
    apply Fin.ext
    simp only [permittedPair] at this
    omega
  subst j
  have hc : b = c := by
    have hh := congrArg (fun p : Fin (2*k+1) × Fin (2*k+1) ↦ p.2.val) h
    cases b <;> cases c <;> simp_all [permittedPair] <;> omega
  subst c
  rfl

theorem permittedPair_surjective (k : ℕ) (i j : Fin (2*k+1))
    (h : Permitted k i j) : ∃ x : Fin k × Bool, permittedPair k x = (i,j) := by
  have hp := (permitted_iff i j).1 h
  have hij : i.val < j.val := h.1
  let a : Fin k := ⟨i.val/2, by omega⟩
  rcases hp.2 with hj | hj | ⟨hj,hl⟩
  · refine ⟨(a,false), ?_⟩
    apply Prod.ext <;> apply Fin.ext <;> simp only [permittedPair, Bool.false_eq_true,
      ↓reduceIte, a] <;> omega
  · refine ⟨(a,true), ?_⟩
    apply Prod.ext <;> apply Fin.ext <;> simp only [permittedPair, ↓reduceIte, a] <;> omega
  · refine ⟨(a,true), ?_⟩
    apply Prod.ext <;> apply Fin.ext <;> simp only [permittedPair, ↓reduceIte, a] <;> omega

def AllowedEntry (k : ℕ) := {p : Fin (2*k+1) × Fin (2*k+1) // Permitted k p.1 p.2}

noncomputable def allowedEntryEquiv (k : ℕ) : (Fin k × Bool) ≃ AllowedEntry k :=
  Equiv.ofBijective (fun x ↦ ⟨permittedPair k x, permittedPair_mem k x⟩) ⟨
    fun _ _ h ↦ permittedPair_injective k (congrArg Subtype.val h),
    by
      intro ⟨⟨i,j⟩,h⟩
      obtain ⟨x,hx⟩ := permittedPair_surjective k i j h
      exact ⟨x, Subtype.ext hx⟩⟩

instance (k : ℕ) : Fintype (AllowedEntry k) := inferInstanceAs
  (Fintype {p : Fin (2*k+1) × Fin (2*k+1) // Permitted k p.1 p.2})

theorem card_allowedEntry (k : ℕ) : Fintype.card (AllowedEntry k) = 2*k := by
  rw [← Fintype.card_congr (allowedEntryEquiv k)]
  simp [Nat.mul_comm]

section Matrices

variable (K : Type*) [Field K] (n : ℕ)

/-- A prescribed family of free entries, all other entries fixed as in the identity. -/
def PatternMatrix (R : Fin n → Fin n → Prop) :=
  {M : Matrix (Fin n) (Fin n) K //
    ∀ i j, ¬R i j → M i j = if i=j then 1 else 0}

noncomputable def patternEquiv (R : Fin n → Fin n → Prop) :
    ({p : Fin n × Fin n // R p.1 p.2} → K) ≃ PatternMatrix K n R := by
  classical
  refine {
    toFun := fun f ↦ ⟨fun i j ↦ if h : R i j then f ⟨(i,j),h⟩ else
      if i=j then 1 else 0, ?_⟩
    invFun := fun M p ↦ M.val p.val.1 p.val.2
    left_inv := ?_
    right_inv := ?_ }
  · intro i j h
    simp [h]
  · intro f
    funext p
    simp [p.property]
  · intro M
    apply Subtype.ext
    funext i j
    by_cases h : R i j
    · simp [h]
    · simp [h, M.property i j h]

instance [Fintype K] (R : Fin n → Fin n → Prop) [DecidableRel R] :
    Fintype (PatternMatrix K n R) := Fintype.ofEquiv _ (patternEquiv K n R)

theorem card_patternMatrix [Fintype K] (R : Fin n → Fin n → Prop) [DecidableRel R] :
    Fintype.card (PatternMatrix K n R) =
      Fintype.card K ^ Fintype.card {p : Fin n × Fin n // R p.1 p.2} := by
  rw [← Fintype.card_congr (patternEquiv K n R)]
  exact Fintype.card_fun

def UpperUnitriangular := PatternMatrix K n (fun i j ↦ i<j)

instance [Fintype K] : Fintype (UpperUnitriangular K n) :=
  inferInstanceAs (Fintype (PatternMatrix K n (fun i j ↦ i<j)))

theorem card_upperUnitriangular [Fintype K] :
    Fintype.card (UpperUnitriangular K n) = Fintype.card K ^ n.choose 2 := by
  change Fintype.card (PatternMatrix K n (fun i j ↦ i < j)) = _
  rw [card_patternMatrix]
  congr 1
  rw [Fintype.card_subtype]
  simpa using Fintype.card_product_filter_lt (α := Fin n)

theorem pattern_isUpperTriangular (R : Fin n → Fin n → Prop)
    (hR : ∀ i j, R i j → i<j) (M : PatternMatrix K n R) :
    M.val.IsUpperTriangular := by
  intro i j hji
  have hn : ¬R i j := fun h ↦ (not_lt_of_gt hji) (hR i j h)
  rw [M.property i j hn]
  have hij : j < i := hji
  simp [ne_of_gt hij]

theorem pattern_diagonal (R : Fin n → Fin n → Prop)
    (hR : ∀ i j, R i j → i<j) (M : PatternMatrix K n R) (i : Fin n) :
    M.val i i = 1 := by
  rw [M.property i i (fun h ↦ (lt_irrefl i) (hR i i h))]
  simp

theorem pattern_det (R : Fin n → Fin n → Prop)
    (hR : ∀ i j, R i j → i<j) (M : PatternMatrix K n R) : M.val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (pattern_isUpperTriangular K n R hR M)]
  simp [pattern_diagonal K n R hR M]

theorem pattern_isUnit (R : Fin n → Fin n → Prop)
    (hR : ∀ i j, R i j → i<j) (M : PatternMatrix K n R) : IsUnit M.val := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [pattern_det K n R hR M]
  exact isUnit_one

end Matrices

def StabilizerPattern (K : Type*) [Field K] (k : ℕ) :=
  PatternMatrix K (2*k+1) (Permitted k)

instance (K : Type*) [Field K] [Fintype K] (k : ℕ) :
    Fintype (StabilizerPattern K k) := inferInstanceAs
  (Fintype (PatternMatrix K (2*k+1) (Permitted k)))

theorem card_stabilizerPattern (K : Type*) [Field K] [Fintype K] (k : ℕ) :
    Fintype.card (StabilizerPattern K k) = Fintype.card K ^ (2*k) := by
  change Fintype.card (PatternMatrix K (2*k+1) (Permitted k)) = _
  rw [card_patternMatrix]
  congr 1
  exact card_allowedEntry k

theorem stabilizerPattern_isUnit (K : Type*) [Field K] (k : ℕ)
    (M : StabilizerPattern K k) : IsUnit M.val :=
  pattern_isUnit K (2*k+1) (Permitted k) (fun _ _ h ↦ h.1) M

end UnboundedSSE.Geometry.WitnessCount
