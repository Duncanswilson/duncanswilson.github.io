import Vendor.DegreeDiameter.CommonBasis
import Geometry.PermutationInversions
import Mathlib

/-!
# Covering complete flags by unitriangular permutation cells

The common-apartment theorem gives a basis adapted to the standard flag.
Normalizing each diagonal coordinate makes this basis unitriangular without
changing any coordinate-subset span, including the permuted flag.
-/

noncomputable section
namespace UnboundedSSE.Geometry.SchubertCover

open Module DegreeDiameter

variable (K : Type*) [Field K] (n : ℕ)

abbrev Coord := Fin n → K

def standardFlag : CompleteFlag K (Coord K n) n :=
  CompleteFlag.ofBasis (Pi.basisFun K (Fin n))

theorem mem_standardFlag_iff (v : Coord K n) (r : Fin (n+1)) :
    v ∈ standardFlag K n r ↔ ∀ j : Fin n, r.val ≤ j.val → v j = 0 := by
  change v ∈ (Pi.basisFun K (Fin n)).flag r ↔ _
  rw [Module.Basis.flag, Module.Basis.mem_span_image]
  simp only [Set.subset_def, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff,
    Pi.basisFun_repr, Fin.lt_def, Fin.val_castSucc]
  constructor
  · intro h j hj
    by_contra hne
    have := h j hne
    omega
  · intro h j hj
    by_contra hnot
    exact hj (h j (by omega))

theorem adapted_basis_upper {b : Basis (Fin n) K (Coord K n)}
    (hb : standardFlag K n = CompleteFlag.ofBasis b) {i j : Fin n}
    (hji : j < i) : b j i = 0 := by
  have hmem := b.self_mem_flag (i := j) (k := j.succ) (by simp)
  change b j ∈ CompleteFlag.ofBasis b j.succ at hmem
  rw [← hb] at hmem
  exact (mem_standardFlag_iff K n _ _).1 hmem i (by exact hji)

theorem adapted_basis_diagonal_ne_zero {b : Basis (Fin n) K (Coord K n)}
    (hb : standardFlag K n = CompleteFlag.ofBasis b) (j : Fin n) : b j j ≠ 0 := by
  intro hz
  have hmem : b j ∈ standardFlag K n j.castSucc := by
    apply (mem_standardFlag_iff K n _ _).2
    intro i hi
    by_cases hij : i = j
    · simpa [hij] using hz
    · apply adapted_basis_upper K n hb
      have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      change j.val < i.val
      change j.val ≤ i.val at hi
      omega
  rw [hb] at hmem
  change b j ∈ b.flag j.castSucc at hmem
  simp at hmem

def normalizedBasis (b : Basis (Fin n) K (Coord K n))
    (hb : standardFlag K n = CompleteFlag.ofBasis b) : Basis (Fin n) K (Coord K n) :=
  b.isUnitSMul (w := fun j => (b j j)⁻¹)
    (fun j => isUnit_iff_ne_zero.mpr (inv_ne_zero (adapted_basis_diagonal_ne_zero K n hb j)))

@[simp] theorem normalizedBasis_apply (b : Basis (Fin n) K (Coord K n))
    (hb : standardFlag K n = CompleteFlag.ofBasis b) (j : Fin n) :
    normalizedBasis K n b hb j = (b j j)⁻¹ • b j := by
  exact Module.Basis.isUnitSMul_apply _ j

theorem normalizedBasis_upper (b : Basis (Fin n) K (Coord K n))
    (hb : standardFlag K n = CompleteFlag.ofBasis b) {i j : Fin n} (hji : j < i) :
    normalizedBasis K n b hb j i = 0 := by
  simp [adapted_basis_upper K n hb hji]

@[simp] theorem normalizedBasis_diag (b : Basis (Fin n) K (Coord K n))
    (hb : standardFlag K n = CompleteFlag.ofBasis b) (j : Fin n) :
    normalizedBasis K n b hb j j = 1 := by
  simp [adapted_basis_diagonal_ne_zero K n hb j]

theorem normalizedBasis_span (b : Basis (Fin n) K (Coord K n))
    (hb : standardFlag K n = CompleteFlag.ofBasis b) (C : Set (Fin n)) :
    Submodule.span K (normalizedBasis K n b hb '' C) = Submodule.span K (b '' C) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    rw [normalizedBasis_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    have hmem := Submodule.smul_mem (Submodule.span K (normalizedBasis K n b hb '' C))
      (b j j) (Submodule.subset_span ⟨j,hj,rfl⟩)
    simpa [smul_smul, adapted_basis_diagonal_ne_zero K n hb j] using hmem

theorem normalizedBasis_permFlag (b : Basis (Fin n) K (Coord K n))
    (hb : standardFlag K n = CompleteFlag.ofBasis b) (w : Equiv.Perm (Fin n)) :
    CompleteFlag.ofBasis ((normalizedBasis K n b hb).reindex w.symm) =
      CompleteFlag.ofBasis (b.reindex w.symm) := by
  apply CompleteFlag.ext
  intro r
  rw [ofBasis_reindex_apply, ofBasis_reindex_apply]
  exact normalizedBasis_span K n b hb (PrefixSet w r)

/-- Every complete flag is a permutation prefix flag of a unitriangular basis. -/
theorem exists_unitriangular_basis (F : CompleteFlag K (Coord K n) n) :
    ∃ (b : Basis (Fin n) K (Coord K n)) (w : Equiv.Perm (Fin n)),
      (∀ i j, j < i → b j i = 0) ∧ (∀ j, b j j = 1) ∧
        F = CompleteFlag.ofBasis (b.reindex w.symm) := by
  obtain ⟨b,w,hb,hF⟩ := common_apartment K (Coord K n) (standardFlag K n) F
  refine ⟨normalizedBasis K n b hb, w, ?_, normalizedBasis_diag K n b hb, ?_⟩
  · intro i j hji
    exact normalizedBasis_upper K n b hb hji
  · rw [normalizedBasis_permFlag]
    exact hF

#print axioms exists_unitriangular_basis

end UnboundedSSE.Geometry.SchubertCover
