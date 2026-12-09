import Geometry.Witnesses
import Geometry.CoordinateSupportLemmas
import Geometry.WitnessUniformity

noncomputable section

namespace UnboundedSSE.Geometry.WitnessCount

variable (K : Type*) [Field K] (k : ℕ)

def matrixWitness (M : UpperUnitriangular K (2*k+1)) : EvenFlag K k :=
  witnessFlag K k (upperBasis K (2*k+1) M)

def witnessFamily : Set (EvenFlag K k) := Set.range (matrixWitness K k)

def reverseSubspaces (F : EvenFlag K k) : Fin k → Submodule K (Ambient K k) :=
  fun h ↦ F.subspace h.rev

theorem reverseSubspaces_injective : Function.Injective (reverseSubspaces K k) := by
  intro F G h
  apply HalfFlag.ext K k
  intro i
  simpa [reverseSubspaces] using congrFun h i.rev

theorem matrixWitness_subspace (M : UpperUnitriangular K (2*k+1)) (i : Fin k) :
    (matrixWitness K k M).subspace i =
      (coordinateSupport K (2*k+1) (witnessIndexSet k i)).map M.val.mulVecLin := by
  change basisSpan K k (upperBasis K (2*k+1) M) (witnessIndexSet k i) = _
  rw [coordinateSupport_eq_span]
  change basisSpan K k ((Pi.basisFun K (Fin (2*k+1))).map
    (Matrix.toLinearEquivOfUnit K (2*k+1) M.val _)) (witnessIndexSet k i) = _
  rw [← basisSpan_map]
  rfl

theorem reverse_matrixWitness (g : upperGroup K (2*k+1)) :
    reverseSubspaces K k (matrixWitness K k (upperGroupEquiv K (2*k+1) g)) =
      g • coordinateFamily K (2*k+1) (witnessCoordinateSets k) := by
  funext h
  rw [reverseSubspaces, matrixWitness_subspace]
  change (coordinateSupport K (2*k+1) (witnessIndexSet k h.rev)).map g.val.val.mulVecLin =
    (coordinateSupport K (2*k+1) (witnessCoordinateSets k h)).map g.val.val.mulVecLin
  congr 2
  ext j
  simp [witnessIndexSet, witnessCoordinateSets, InWitnessSet]

theorem reverse_matrixWitness_matrix (M : UpperUnitriangular K (2*k+1)) :
    reverseSubspaces K k (matrixWitness K k M) =
      (upperGroupEquiv K (2*k+1)).symm M •
        coordinateFamily K (2*k+1) (witnessCoordinateSets k) := by
  simpa using reverse_matrixWitness K k ((upperGroupEquiv K (2*k+1)).symm M)

/-- The actual witness flags, not merely a list of formal dimensions, form the
same orbit as the coordinate-subspace family counted above. -/
def witnessFamilyEquivOrbit : witnessFamily K k ≃
    MulAction.orbit (upperGroup K (2*k+1))
      (coordinateFamily K (2*k+1) (witnessCoordinateSets k)) := by
  refine Equiv.ofBijective (fun F ↦ ⟨reverseSubspaces K k F.val, ?_⟩) ⟨?_,?_⟩
  · obtain ⟨M,hM⟩ := F.property
    rw [← hM]
    refine ⟨(upperGroupEquiv K (2*k+1)).symm M, ?_⟩
    simpa using (reverse_matrixWitness K k ((upperGroupEquiv K (2*k+1)).symm M)).symm
  · intro F G h
    apply Subtype.ext
    apply reverseSubspaces_injective K k
    exact congrArg Subtype.val h
  · intro ⟨Y,hy⟩
    obtain ⟨g,hg⟩ := hy
    refine ⟨⟨matrixWitness K k (upperGroupEquiv K (2*k+1) g), ⟨_,rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change reverseSubspaces K k (matrixWitness K k (upperGroupEquiv K (2*k+1) g)) = Y
    rw [reverse_matrixWitness]
    exact hg

instance [Fintype K] : Fintype (witnessFamily K k) :=
  (Set.finite_range (matrixWitness K k)).fintype

theorem card_witnessFamily [Fintype K] :
    Fintype.card (witnessFamily K k) = Fintype.card K ^ (2*k^2-k) := by
  rw [Fintype.card_congr (witnessFamilyEquivOrbit K k), card_witnessCoordinateOrbit]

def witnessSample (M : UpperUnitriangular K (2*k+1)) : witnessFamily K k :=
  ⟨matrixWitness K k M, ⟨M,rfl⟩⟩

end UnboundedSSE.Geometry.WitnessCount
