import Geometry.Exposure
import Geometry.WitnessOrbit
import Geometry.Witnesses

/-!
# Uniform independent upper-triangular columns

A product of finite column-coordinate spaces parametrizes precisely the upper
unitriangular matrices. Column events are bounded using the actual affine-slice
counts proved in `Separation`.
-/

noncomputable section
namespace UnboundedSSE.Geometry.Separation
open Module Submodule
open WitnessCount

variable (K : Type*) [Field K] (n : ℕ)

abbrev ColumnSamples := (j : Fin n) → (Fin j.val → K)

/-- Column with prescribed lower-index coordinates, diagonal entry one, and
zero coordinates above its diagonal position. -/
def exposedColumn (j : Fin n) (a : Fin j.val → K) : Fin n → K :=
  fun i ↦ if h : i.val < j.val then a ⟨i.val, h⟩ else if i = j then 1 else 0

@[simp] theorem exposedColumn_low (j : Fin n) (a : Fin j.val → K)
    (i : Fin j.val) : exposedColumn K n j a ⟨i.val, lt_trans i.isLt j.isLt⟩ = a i := by
  simp [exposedColumn, i.isLt]

@[simp] theorem exposedColumn_diagonal (j : Fin n) (a : Fin j.val → K) :
    exposedColumn K n j a j = 1 := by simp [exposedColumn]

theorem exposedColumn_injective (j : Fin n) : Function.Injective (exposedColumn K n j) := by
  intro a b h
  funext i
  have h' := congrFun h (⟨i.val, lt_trans i.isLt j.isLt⟩ : Fin n)
  simpa using h'

/-- The independent-coordinate sample space is exactly the matrix sample space. -/
def columnsEquivUpper : ColumnSamples K n ≃ UpperUnitriangular K n where
  toFun a := ⟨fun i j ↦ exposedColumn K n j (a j) i, by
    intro i j hij
    simp only [exposedColumn]
    have h : ¬i.val < j.val := hij
    simp [h]⟩
  invFun M j i := M.val ⟨i.val, lt_trans i.isLt j.isLt⟩ j
  left_inv a := by funext j i; simp
  right_inv M := by
    apply Subtype.ext
    funext i j
    change exposedColumn K n j (fun l ↦ M.val ⟨l.val, lt_trans l.isLt j.isLt⟩ j) i = M.val i j
    by_cases hij : i.val < j.val
    · simp [exposedColumn, hij]
    · simp only [exposedColumn, dif_neg hij]
      exact (M.property i j hij).symm

/-- Standard prefix subspace in any finite coordinate dimension. -/
def columnPrefix (j : ℕ) : Submodule K (Fin n → K) :=
  coordinateSupport K n {i | i.val < j}

@[simp] theorem mem_columnPrefix (j : ℕ) (v : Fin n → K) :
    v ∈ columnPrefix K n j ↔ ∀ i, j ≤ i.val → v i = 0 := by
  simp [columnPrefix, coordinateSupport]

/-- A fresh column is uniform on the actual affine translate `e_j+F_j`. -/
theorem exposedColumn_sub_mem (j : Fin n) (a : Fin j.val → K) :
    exposedColumn K n j a - Pi.single j 1 ∈ columnPrefix K n j.val := by
  rw [mem_columnPrefix]
  intro i hi
  have h : ¬i.val < j.val := by omega
  by_cases hij : i = j
  · subst i; simp
  · simp [Pi.sub_apply, exposedColumn, h, hij]

/-- The prefix subspace is linearly equivalent to its free coordinates. -/
def prefixEquiv (j : ℕ) (hj : j ≤ n) : (Fin j → K) ≃ₗ[K] columnPrefix K n j where
  toFun a := ⟨fun i ↦ if h : i.val < j then a ⟨i.val,h⟩ else 0, by
    rw [mem_columnPrefix]
    intro i hi
    simp [show ¬ i.val < j by omega]⟩
  invFun v i := v.val ⟨i.val, lt_of_lt_of_le i.isLt hj⟩
  left_inv a := by funext i; simp [i.isLt]
  right_inv v := by
    apply Subtype.ext
    funext i
    by_cases hi : i.val < j
    · simp [hi]
    · have hz := (mem_columnPrefix K n j v.val).mp v.property i (by omega)
      simp [hi, hz]
  map_add' a b := by apply Subtype.ext; funext i; by_cases h : i.val < j <;> simp [h]
  map_smul' c a := by apply Subtype.ext; funext i; by_cases h : i.val < j <;> simp [h]

@[simp] theorem finrank_columnPrefix (j : ℕ) (hj : j ≤ n) :
    finrank K (columnPrefix K n j) = j := by
  rw [← (prefixEquiv K n j hj).finrank_eq]
  simp

@[simp] theorem card_columnPrefix [Finite K] (j : ℕ) (hj : j ≤ n) :
    Nat.card (columnPrefix K n j) = Nat.card K ^ j := by
  rw [Module.natCard_eq_pow_finrank (K := K), finrank_columnPrefix K n j hj]

/-- A first-column event, counted directly in its independent coordinate space. -/
theorem first_column_event_bound [Finite K] (j : Fin n)
    (W : Submodule K (Fin n → K))
    (hd : finrank K ↥(columnPrefix K n j.val ⊔ span K {Pi.single j 1}) = finrank K W)
    (hne : columnPrefix K n j.val ⊔ span K {Pi.single j 1} ≠ W) :
    Nat.card K * Nat.card {a : Fin j.val → K // exposedColumn K n j a ∈ W} ≤
      Nat.card (Fin j.val → K) := by
  let f : {a : Fin j.val → K // exposedColumn K n j a ∈ W} →
      Slice (columnPrefix K n j.val) W (Pi.single j 1) :=
    fun a ↦ ⟨exposedColumn K n j a.val, exposedColumn_sub_mem K n j a.val, a.property⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply exposedColumn_injective K n j
    exact congrArg Subtype.val h
  have hc := Nat.card_le_card_of_injective f hf
  calc
    Nat.card K * Nat.card {a : Fin j.val → K // exposedColumn K n j a ∈ W} ≤
        Nat.card K * Nat.card (Slice (columnPrefix K n j.val) W (Pi.single j 1)) :=
      Nat.mul_le_mul_left _ hc
    _ ≤ Nat.card (columnPrefix K n j.val) := first_column_count _ W _ hd hne
    _ = Nat.card (Fin j.val → K) := (Nat.card_congr (prefixEquiv K n j.val (Nat.le_of_lt j.isLt)).toEquiv).symm

/-- Conditional first-intersection count in one actual column-coordinate space. -/
theorem fresh_column_event_bound [Finite K] (j : Fin n)
    (W A : Submodule K (Fin n → K)) (hAU : A ≤ columnPrefix K n j.val)
    (hdis : Disjoint W A) (c : ℕ)
    (hd : c + finrank K ↥(columnPrefix K n j.val ⊓ W) + finrank K A ≤ j.val) :
    Nat.card K ^ c * Nat.card {a : Fin j.val → K //
      W ⊓ (A ⊔ span K {exposedColumn K n j a}) ≠ ⊥} ≤ Nat.card (Fin j.val → K) := by
  let f : {a : Fin j.val → K // W ⊓ (A ⊔ span K {exposedColumn K n j a}) ≠ ⊥} →
      BadColumn (columnPrefix K n j.val) W A (Pi.single j 1) :=
    fun a ↦ ⟨exposedColumn K n j a.val, exposedColumn_sub_mem K n j a.val, a.property⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply exposedColumn_injective K n j
    exact congrArg Subtype.val h
  have hc := Nat.card_le_card_of_injective f hf
  calc
    Nat.card K ^ c * Nat.card {a : Fin j.val → K //
        W ⊓ (A ⊔ span K {exposedColumn K n j a}) ≠ ⊥} ≤
        Nat.card K ^ c * Nat.card (BadColumn (columnPrefix K n j.val) W A (Pi.single j 1)) :=
      Nat.mul_le_mul_left _ hc
    _ ≤ Nat.card (columnPrefix K n j.val) :=
      scaled_card_badColumn_le _ W A _ hAU hdis c (by simpa using hd)
    _ = Nat.card (Fin j.val → K) :=
      (Nat.card_congr (prefixEquiv K n j.val (Nat.le_of_lt j.isLt)).toEquiv).symm

end UnboundedSSE.Geometry.Separation
