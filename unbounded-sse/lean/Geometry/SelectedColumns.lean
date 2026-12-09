import Geometry.ColumnExposure

/-!
# Prefixes of the selected witness columns

This file exposes the deterministic first-intersection events in the random
upper-triangular witness construction.
-/

noncomputable section
namespace UnboundedSSE.Geometry.Separation
open Module Submodule

variable (K : Type*) [Field K] (n : ℕ)

/-- Selected indices: the anchor and every index after the omitted next one. -/
def Selected (a : ℕ) (i : Fin n) : Prop := i.val = a ∨ a + 2 ≤ i.val

/-- Span of selected columns exposed strictly before position `j`. -/
def selectedSpan (a : ℕ) (samples : ColumnSamples K n) (j : ℕ) :
    Submodule K (Fin n → K) :=
  span K ((fun i ↦ exposedColumn K n i (samples i)) '' {i | Selected n a i ∧ i.val < j})

theorem columnPrefix_mono {i j : ℕ} (h : i ≤ j) :
    columnPrefix K n i ≤ columnPrefix K n j := by
  intro v hv
  rw [mem_columnPrefix] at hv ⊢
  intro l hl
  exact hv l (h.trans hl)

theorem exposedColumn_mem_succ (j : Fin n) (b : Fin j.val → K) :
    exposedColumn K n j b ∈ columnPrefix K n (j.val + 1) := by
  rw [mem_columnPrefix]
  intro i hi
  have h : ¬i.val < j.val := by omega
  have hne : i ≠ j := by intro he; subst i; omega
  simp [exposedColumn, h, hne]

theorem exposedColumn_not_mem (j : Fin n) (b : Fin j.val → K) :
    exposedColumn K n j b ∉ columnPrefix K n j.val := by
  intro h
  have hz := (mem_columnPrefix K n j.val _).mp h j (le_refl _)
  simp at hz

theorem selectedSpan_le_prefix (a : ℕ) (samples : ColumnSamples K n) (j : ℕ) :
    selectedSpan K n a samples j ≤ columnPrefix K n j := by
  apply span_le.mpr
  rintro x ⟨i, hi, rfl⟩
  have hil : i.val < j := hi.2
  exact columnPrefix_mono K n (by omega : i.val+1 ≤ j)
    (exposedColumn_mem_succ K n i (samples i))

@[simp] theorem selectedSpan_zero (a : ℕ) (samples : ColumnSamples K n) :
    selectedSpan K n a samples 0 = ⊥ := by
  simp [selectedSpan]

theorem selectedSpan_mono (a : ℕ) (samples : ColumnSamples K n) :
    Monotone (selectedSpan K n a samples) := by
  intro i j hij
  apply span_mono
  exact Set.image_mono (fun _ hx ↦ ⟨hx.1, lt_of_lt_of_le hx.2 hij⟩)

theorem selectedSpan_succ (a : ℕ) (samples : ColumnSamples K n) (j : Fin n)
    (hj : Selected n a j) :
    selectedSpan K n a samples (j.val+1) =
      selectedSpan K n a samples j.val ⊔ span K {exposedColumn K n j (samples j)} := by
  have hs : {i : Fin n | Selected n a i ∧ i.val < j.val+1} =
      {i : Fin n | Selected n a i ∧ i.val < j.val} ∪ {j} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro h
      by_cases hlt : i.val < j.val
      · exact Or.inl ⟨h.1, hlt⟩
      · exact Or.inr (Fin.ext (by omega))
    · rintro (h|rfl)
      · exact ⟨h.1, by omega⟩
      · exact ⟨hj, by omega⟩
  simp only [selectedSpan, hs, Set.image_union, Set.image_singleton, span_union]

theorem selectedSpan_succ_of_not_selected (a : ℕ) (samples : ColumnSamples K n)
    (j : Fin n) (hj : ¬Selected n a j) :
    selectedSpan K n a samples (j.val+1) = selectedSpan K n a samples j.val := by
  unfold selectedSpan
  congr 2
  ext i
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    by_contra hlt
    have he : i = j := Fin.ext (by omega)
    exact hj (he ▸ h.1)
  · intro h
    exact ⟨h.1, by omega⟩

/-- A nonzero final intersection has a first selected column responsible for it. -/
theorem exists_first_intersection (a : ℕ) (samples : ColumnSamples K n)
    (W : Submodule K (Fin n → K))
    (h : W ⊓ selectedSpan K n a samples n ≠ ⊥) :
    ∃ j : Fin n, Selected n a j ∧
      Disjoint W (selectedSpan K n a samples j.val) ∧
      W ⊓ (selectedSpan K n a samples j.val ⊔
        span K {exposedColumn K n j (samples j)}) ≠ ⊥ := by
  let P : ℕ → Prop := fun m ↦ W ⊓ selectedSpan K n a samples m ≠ ⊥
  have hex : ∃ m, P m := ⟨n,h⟩
  have hn := Nat.find_spec hex
  have hmin := Nat.find_min' hex h
  have hp : 0 < Nat.find hex := by
    by_contra hn0
    have hz : Nat.find hex = 0 := by omega
    simp [P, hz] at hn
  let j : Fin n := ⟨Nat.find hex - 1, by omega⟩
  have hj : j.val + 1 = Nat.find hex := by simp only [j]; omega
  have hprev : W ⊓ selectedSpan K n a samples j.val = ⊥ := by
    have hm := Nat.find_min hex (show j.val < Nat.find hex by simp only [j]; omega)
    simpa [P] using hm
  have hsel : Selected n a j := by
    by_contra hs
    have he := selectedSpan_succ_of_not_selected K n a samples j hs
    rw [hj] at he
    exact hn (by simpa [P, he] using hprev)
  refine ⟨j,hsel,disjoint_iff.mpr hprev,?_⟩
  rw [← selectedSpan_succ K n a samples j hsel, hj]
  exact hn

/-- Before the anchor, no selected column has been exposed. -/
theorem selectedSpan_anchor (a : ℕ) (samples : ColumnSamples K n) :
    selectedSpan K n a samples a = ⊥ := by
  have hs : {i : Fin n | Selected n a i ∧ i.val < a} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    rcases h.1 with h1|h2 <;> omega
  simp [selectedSpan, hs]

/-- Enumerates the selected positions strictly before a later column. -/
def priorIndex (a : ℕ) (j : Fin n) (haj : a+2 ≤ j.val)
    (l : Fin (j.val-a-1)) : Fin n :=
  ⟨if l.val=0 then a else a+l.val+1, by
    have hl := l.isLt
    have hj := j.isLt
    split_ifs <;> omega⟩

theorem priorIndex_range (a : ℕ) (j : Fin n) (haj : a+2 ≤ j.val) :
    Set.range (priorIndex n a j haj) = {i : Fin n | Selected n a i ∧ i.val < j.val} := by
  ext i
  constructor
  · rintro ⟨l,rfl⟩
    have hl := l.isLt
    simp only [priorIndex, Selected, Set.mem_ofPred_eq]
    split_ifs <;> omega
  · intro hi
    have hij : i.val < j.val := hi.2
    rcases hi.1 with hia|hia
    · refine ⟨⟨0, by omega⟩, ?_⟩
      apply Fin.ext
      simpa [priorIndex] using hia.symm
    · refine ⟨⟨i.val-a-1, by omega⟩, ?_⟩
      apply Fin.ext
      simp only [priorIndex]
      split_ifs <;> omega

/-- The preceding selected span has at most `j-a-1` dimensions. -/
theorem finrank_selectedSpan_le (a : ℕ) (samples : ColumnSamples K n)
    (j : Fin n) (haj : a+2 ≤ j.val) :
    finrank K (selectedSpan K n a samples j.val) ≤ j.val-a-1 := by
  classical
  let f : Fin (j.val-a-1) → (Fin n → K) :=
    fun l ↦ exposedColumn K n (priorIndex n a j haj l) (samples (priorIndex n a j haj l))
  have hs : selectedSpan K n a samples j.val = span K (Set.range f) := by
    unfold selectedSpan
    rw [← priorIndex_range n a j haj]
    congr 1
    ext x
    constructor
    · rintro ⟨i,⟨l,rfl⟩,rfl⟩
      exact ⟨l,rfl⟩
    · rintro ⟨l,rfl⟩
      exact ⟨priorIndex n a j haj l,⟨l,rfl⟩,rfl⟩
  rw [hs]
  have hr := finrank_span_le_card (R := K) (Set.range f)
  have hc := Fintype.card_range_le f
  rw [Set.toFinset_card] at hr
  simpa using hr.trans hc

/-- Earlier spans depend only on earlier column coordinates. -/
theorem selectedSpan_congr (a : ℕ) (samples other : ColumnSamples K n) (j : ℕ)
    (h : ∀ i : Fin n, i.val < j → samples i = other i) :
    selectedSpan K n a samples j = selectedSpan K n a other j := by
  unfold selectedSpan
  congr 1
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨i,hi,?_⟩
    simp only [h i hi.2]
  · rintro ⟨i,hi,rfl⟩
    refine ⟨i,hi,?_⟩
    simp only [h i hi.2]

/-- Fix all coordinates except the chosen column. -/
def insertColumn (j : Fin n)
    (rest : (i : {i : Fin n // i ≠ j}) → (Fin i.val.val → K))
    (b : Fin j.val → K) : ColumnSamples K n :=
  (Equiv.piSplitAt j (fun i : Fin n ↦ Fin i.val → K)).symm (b,rest)

omit [Field K] in
@[simp] theorem insertColumn_self (j : Fin n)
    (rest : (i : {i : Fin n // i ≠ j}) → (Fin i.val.val → K)) (b : Fin j.val → K) :
    insertColumn K n j rest b j = b := by simp [insertColumn]

theorem selectedSpan_insertColumn (a : ℕ) (j : Fin n)
    (rest : (i : {i : Fin n // i ≠ j}) → (Fin i.val.val → K))
    (b c : Fin j.val → K) :
    selectedSpan K n a (insertColumn K n j rest b) j.val =
      selectedSpan K n a (insertColumn K n j rest c) j.val := by
  apply selectedSpan_congr
  intro i hi
  have hij : i ≠ j := by intro h; subst i; omega
  simp [insertColumn, Equiv.piSplitAt, hij]

end UnboundedSSE.Geometry.Separation
