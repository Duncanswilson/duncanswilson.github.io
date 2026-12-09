import Geometry.Witnesses
import Geometry.WitnessOrbit

/-! Coordinate-support and matrix-column descriptions of the actual witnesses. -/

noncomputable section
namespace UnboundedSSE.Geometry
open Module Submodule
open WitnessCount

variable (K : Type*) [Field K] (k : ℕ)

theorem basisSpan_standard_eq_coordinateSupport (s : Set (Fin (2*k+1))) :
    basisSpan K k (Pi.basisFun K (Fin (2*k+1))) s =
      coordinateSupport K (2*k+1) s := by
  ext v
  rw [basisSpan, (Pi.basisFun K (Fin (2*k+1))).mem_span_image,
    mem_coordinateSupport]
  constructor
  · intro h i hi
    by_contra hv
    apply hi
    apply h
    simpa only [Finset.mem_coe, Finsupp.mem_support_iff, Pi.basisFun_repr] using hv
  · intro h i hi
    by_contra hn
    have hz := h i hn
    have hne : v i ≠ 0 := by
      simpa only [Finset.mem_coe, Finsupp.mem_support_iff, Pi.basisFun_repr] using hi
    exact hne hz

theorem basisPrefix_standard_eq_coordinateSupport (r : ℕ) :
    basisPrefix K k (Pi.basisFun K (Fin (2*k+1))) r =
      coordinateSupport K (2*k+1) {i | i.val < r} :=
  basisSpan_standard_eq_coordinateSupport K k _

theorem witnessFlag_upperBasis_subspace
    (M : UpperUnitriangular K (2*k+1)) (i : Fin k) :
    (witnessFlag K k (upperBasis K (2*k+1) M)).subspace i =
      span K ((fun j r ↦ M.val r j) '' witnessIndexSet k i) := by
  change span K ((upperBasis K (2*k+1) M) '' witnessIndexSet k i) = _
  have heq : (upperBasis K (2*k+1) M : Fin (2*k+1) → Ambient K k) =
      fun j r ↦ M.val r j := by
    funext j r
    exact upperBasis_apply K (2*k+1) M j r
  rw [heq]

theorem witnessFlag_upperBasis_eq_map
    (M : UpperUnitriangular K (2*k+1)) (i : Fin k) :
    (witnessFlag K k (upperBasis K (2*k+1) M)).subspace i =
      (coordinateSupport K (2*k+1) (witnessIndexSet k i)).map M.val.mulVecLin := by
  rw [← basisSpan_standard_eq_coordinateSupport]
  rw [witnessFlag_upperBasis_subspace, basisSpan, map_span]
  congr 1
  rw [Set.image_image]
  congr 1
  funext j r
  simp [Pi.basisFun_apply]

/-- Every upper-unitriangular basis has the same prefix filtration as the
standard coordinate basis. -/
theorem basisPrefix_upperBasis (M : UpperUnitriangular K (2*k+1))
    (r : ℕ) (hr : r ≤ 2*k+1) :
    basisPrefix K k (upperBasis K (2*k+1) M) r =
      basisPrefix K k (Pi.basisFun K (Fin (2*k+1))) r := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply span_le.mpr
    rintro x ⟨j, hj, rfl⟩
    rw [basisPrefix_standard_eq_coordinateSupport]
    intro i hi
    have hij : ¬ i < j := by
      change ¬i.val < j.val
      change ¬i.val < r at hi
      change j.val < r at hj
      omega
    have hne : i ≠ j := by
      intro heq
      subst i
      exact hi hj
    rw [upperBasis_apply, M.property i j hij, if_neg hne]
  · rw [finrank_basisPrefix K k _ r hr, finrank_basisPrefix K k _ r hr]

theorem basisEven_upperBasis (M : UpperUnitriangular K (2*k+1)) :
    basisEven K k (upperBasis K (2*k+1) M) =
      basisEven K k (Pi.basisFun K (Fin (2*k+1))) := by
  apply HalfFlag.ext K k
  intro i
  exact basisPrefix_upperBasis K k M _ (by have := i.isLt; omega)

theorem basisOdd_upperBasis (M : UpperUnitriangular K (2*k+1)) :
    basisOdd K k (upperBasis K (2*k+1) M) =
      basisOdd K k (Pi.basisFun K (Fin (2*k+1))) := by
  apply HalfFlag.ext K k
  intro i
  exact basisPrefix_upperBasis K k M _ (by have := i.isLt; omega)

theorem basisEven_standard_eq_coordinateEven :
    basisEven K k (Pi.basisFun K (Fin (2*k+1))) = coordinateEven K k := by
  apply HalfFlag.ext K k
  intro i
  exact basisPrefix_eq_range K k _ _ (by have := i.isLt; omega)

theorem basisOdd_standard_eq_coordinateOdd :
    basisOdd K k (Pi.basisFun K (Fin (2*k+1))) = coordinateOdd K k := by
  apply HalfFlag.ext K k
  intro i
  exact basisPrefix_eq_range K k _ _ (by have := i.isLt; omega)

#print axioms witnessFlag_upperBasis_eq_map
#print axioms basisPrefix_upperBasis

end UnboundedSSE.Geometry
