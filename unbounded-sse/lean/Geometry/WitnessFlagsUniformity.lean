import Geometry.WitnessFlagsOrbit

noncomputable section

namespace UnboundedSSE.Geometry.WitnessCount

variable (K : Type*) [Field K] (k : ℕ)

def witnessFiberEquivStabilizer (F : witnessFamily K k) :
    {M : UpperUnitriangular K (2*k+1) // witnessSample K k M = F} ≃
      MulAction.stabilizer (upperGroup K (2*k+1))
        (coordinateFamily K (2*k+1) (witnessCoordinateSets k)) := by
  let M0 := Classical.choose F.property
  have hM0 : matrixWitness K k M0 = F.val := Classical.choose_spec F.property
  let act : upperGroup K (2*k+1) → (Fin k → Submodule K (Fin (2*k+1) → K)) :=
    fun g h ↦ (coordinateSupport K (2*k+1) (witnessCoordinateSets k h)).map g.val.val.mulVecLin
  let e : {M : UpperUnitriangular K (2*k+1) // witnessSample K k M = F} ≃
      {g : upperGroup K (2*k+1) // act g = act ((upperGroupEquiv K (2*k+1)).symm M0)} :=
    Equiv.subtypeEquiv (upperGroupEquiv K (2*k+1)).symm (by
      intro M
      constructor
      · intro h
        have hF : matrixWitness K k M = matrixWitness K k M0 :=
          (congrArg Subtype.val h).trans hM0.symm
        funext i
        change (coordinateSupport K (2*k+1) (witnessCoordinateSets k i)).map
            (((upperGroupEquiv K (2*k+1)).symm M).val.val).mulVecLin =
          (coordinateSupport K (2*k+1) (witnessCoordinateSets k i)).map
            (((upperGroupEquiv K (2*k+1)).symm M0).val.val).mulVecLin
        rw [upperGroupEquiv_symm_val, upperGroupEquiv_symm_val]
        have hi := congrArg (fun X : EvenFlag K k ↦ X.subspace i.rev) hF
        rw [matrixWitness_subspace, matrixWitness_subspace] at hi
        simpa [witnessIndexSet, witnessCoordinateSets, InWitnessSet] using hi
      · intro h
        apply Subtype.ext
        change matrixWitness K k M = F.val
        rw [← hM0]
        apply HalfFlag.ext K k
        intro i
        rw [matrixWitness_subspace, matrixWitness_subspace]
        have hi := congrFun h i.rev
        change (coordinateSupport K (2*k+1) (witnessCoordinateSets k i.rev)).map
            (((upperGroupEquiv K (2*k+1)).symm M).val.val).mulVecLin =
          (coordinateSupport K (2*k+1) (witnessCoordinateSets k i.rev)).map
            (((upperGroupEquiv K (2*k+1)).symm M0).val.val).mulVecLin at hi
        rw [upperGroupEquiv_symm_val, upperGroupEquiv_symm_val] at hi
        simpa [witnessIndexSet, witnessCoordinateSets, InWitnessSet] using hi)
  exact e.trans (orbitFiberEquivStabilizer
    (coordinateFamily K (2*k+1) (witnessCoordinateSets k))
    ((upperGroupEquiv K (2*k+1)).symm M0))

theorem card_witnessFiber [Fintype K] (F : witnessFamily K k) :
    Nat.card {M : UpperUnitriangular K (2*k+1) // witnessSample K k M = F} =
      Fintype.card K ^ (2*k) := by
  classical
  rw [Nat.card_congr (witnessFiberEquivStabilizer K k F), Nat.card_eq_fintype_card,
    card_familyStabilizer]
  congr 1
  exact card_allowedEntry k

/-- The triangular-basis sampling used in the paper is exactly uniform on
the actual witness flags: each flag has q^(2k) representing matrices. -/
theorem card_witnessSamples_with [Fintype K] (P : witnessFamily K k → Prop) :
    Nat.card {M : UpperUnitriangular K (2*k+1) // P (witnessSample K k M)} =
      Nat.card {F : witnessFamily K k // P F} * Fintype.card K ^ (2*k) :=
  card_preimage_of_uniform_fibers (witnessSample K k) _ (card_witnessFiber K k) P

theorem card_allWitnessSamples [Fintype K] :
    Nat.card (UpperUnitriangular K (2*k+1)) =
      Nat.card (witnessFamily K k) * Fintype.card K ^ (2*k) := by
  simpa using card_witnessSamples_with K k (fun _ ↦ True)

/-- Transfer a sample proportion bound to the actual witness flags. -/
theorem witness_ratio_transfer [Fintype K] (P : witnessFamily K k → Prop)
    (eta : ℚ)
    (h : (Nat.card {M : UpperUnitriangular K (2*k+1) // P (witnessSample K k M)} : ℚ) ≤
      eta * Nat.card (UpperUnitriangular K (2*k+1))) :
    (Nat.card {F : witnessFamily K k // P F} : ℚ) ≤ eta * Nat.card (witnessFamily K k) := by
  rw [card_witnessSamples_with, card_allWitnessSamples] at h
  push_cast at h
  have hp : (0:ℚ) < (Fintype.card K : ℚ) ^ (2*k) := by positivity
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith

end UnboundedSSE.Geometry.WitnessCount
