import Geometry.SeparationBound
import Geometry.SeparationSummation
import Geometry.WitnessFlagsUniformity
import Geometry.PrivateDestinations

/-!
# Separation of the actual witness family

This joins the independent-column estimates, first-intersection cover, pivot
charging, and uniform orbit sampling. The conclusion concerns actual flags
and actual short incidence walks.
-/

noncomputable section
namespace UnboundedSSE.Geometry.Separation
open Module Submodule
open WitnessCount

variable (K : Type*) [Field K] (k : ℕ)

/-- An arbitrary rank-r rival subspace meets only the stated fraction of sampled
witness subspaces. This is the complete successive-exposure counting bound. -/
theorem sampled_subspace_separation [Finite K] (anchor : Fin (2*k+1))
    (W : Submodule K (Ambient K k)) (hW : finrank K W = anchor.val+1)
    (hne : columnPrefix K (2*k+1) (anchor.val+1) ≠ W)
    (hq : 2 ≤ Nat.card K) :
    (Nat.card {s : ColumnSamples K (2*k+1) //
      W ⊓ selectedSpan K (2*k+1) anchor.val s (2*k+1) ≠ ⊥} : ℚ) ≤
      (1/(Nat.card K:ℚ) + 1/((Nat.card K:ℚ)-1)) * Nat.card (ColumnSamples K (2*k+1)) := by
  classical
  let b := standardBasis K k
  let A : ColumnSamples K (2*k+1) → Prop :=
    fun s ↦ exposedColumn K (2*k+1) anchor (s anchor) ∈ W
  let T : ColumnSamples K (2*k+1) → Prop :=
    fun s ↦ W ⊓ selectedSpan K (2*k+1) anchor.val s (2*k+1) ≠ ⊥
  let E : Pivot K k b W → ColumnSamples K (2*k+1) → Prop :=
    fun j s ↦ anchor.val+2 ≤ j.val.val ∧ FirstAt K (2*k+1) anchor.val W j.val s
  apply separation_card_bound K k b W A T E hq
  · intro s hs
    exact actual_first_events_cover K k anchor W s hs
  · apply card_anchor_scaled_le K (2*k+1) anchor W
    · rw [← columnPrefix_succ K k anchor, finrank_columnPrefix K (2*k+1) _ (by omega), hW]
    · rwa [← columnPrefix_succ K k anchor]
  · intro j
    by_cases hj : anchor.val+2 ≤ j.val.val
    · have hE : Nat.card {s : ColumnSamples K (2*k+1) // E j s} =
          Nat.card {s : ColumnSamples K (2*k+1) // FirstAt K (2*k+1) anchor.val W j.val s} := by
        exact Nat.card_congr ((Equiv.refl (ColumnSamples K (2*k+1))).subtypeEquiv
          (by intro s; simp [E,hj]))
      rw [hE]
      have hb := card_later_firstAt_scaled_le K (2*k+1) anchor.val W hW j.val hj
      rw [columnPrefix_eq_basisPrefix K k] at hb
      simpa [rankProfile, b, hW] using hb
    · have : IsEmpty {s : ColumnSamples K (2*k+1) // E j s} := by
        constructor
        intro s
        exact hj s.property.1
      simp

/-- Different odd flags differ at at least one actual subspace rank. -/
theorem rival_rank_exists (z : OddFlag K k)
    (hne : z ≠ basisOdd K k (standardBasis K k)) :
    ∃ i : Fin k, z.subspace i ≠ columnPrefix K (2*k+1) (2*i.val+1) := by
  by_contra h
  push Not at h
  apply hne
  apply HalfFlag.ext K k
  intro i
  simpa [basisOdd, columnPrefix_eq_basisPrefix] using h i

/-- Short incidence reachability is contained in the sampled subspace event
at any rank where the rival flag differs from the base flag. -/
theorem short_reach_sample_implies_intersection (z : OddFlag K k) (i : Fin k)
    (s : ColumnSamples K (2*k+1))
    (h : ShortOddReach K k z (matrixWitness K k (columnsEquivUpper K (2*k+1) s))) :
    z.subspace i ⊓ selectedSpan K (2*k+1) (2*i.val) s (2*k+1) ≠ ⊥ := by
  have hi := ShortOddReach.intersection K k h i
  change z.subspace i ⊓ (witnessFlag K k (upperBasis K (2*k+1)
    (columnsEquivUpper K (2*k+1) s))).subspace i.rev ≠ ⊥ at hi
  rw [← selectedSpan_eq_witness_subspace K k s i.rev] at hi
  simpa using hi

/-- Full separation estimate for independent triangular samples and actual
short odd-to-even incidence reachability. -/
theorem sampled_short_reach_separation [Finite K] (z : OddFlag K k)
    (hne : z ≠ basisOdd K k (standardBasis K k)) (hq : 2 ≤ Nat.card K) :
    (Nat.card {s : ColumnSamples K (2*k+1) //
      ShortOddReach K k z (matrixWitness K k (columnsEquivUpper K (2*k+1) s))} : ℚ) ≤
      (1/(Nat.card K:ℚ)+1/((Nat.card K:ℚ)-1)) * Nat.card (ColumnSamples K (2*k+1)) := by
  classical
  obtain ⟨i,hi⟩ := rival_rank_exists K k z hne
  let anchor : Fin (2*k+1) := ⟨2*i.val,by have := i.isLt; omega⟩
  have hW : finrank K (z.subspace i) = anchor.val+1 := z.finrank_subspace i
  have hne' : columnPrefix K (2*k+1) (anchor.val+1) ≠ z.subspace i := hi.symm
  have hb := sampled_subspace_separation K k anchor (z.subspace i) hW hne' hq
  let f : {s : ColumnSamples K (2*k+1) //
      ShortOddReach K k z (matrixWitness K k (columnsEquivUpper K (2*k+1) s))} →
      {s : ColumnSamples K (2*k+1) // z.subspace i ⊓ selectedSpan K (2*k+1) anchor.val s (2*k+1) ≠ ⊥} :=
    fun s ↦ ⟨s.val,short_reach_sample_implies_intersection K k z i s.val s.property⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun s : {s : ColumnSamples K (2*k+1) //
      z.subspace i ⊓ selectedSpan K (2*k+1) anchor.val s (2*k+1) ≠ ⊥} ↦ s.val) h
  have hc := Nat.card_le_card_of_injective f hf
  have hc' : (Nat.card {s : ColumnSamples K (2*k+1) //
      ShortOddReach K k z (matrixWitness K k (columnsEquivUpper K (2*k+1) s))} : ℚ) ≤
      Nat.card {s : ColumnSamples K (2*k+1) //
        z.subspace i ⊓ selectedSpan K (2*k+1) anchor.val s (2*k+1) ≠ ⊥} := by exact_mod_cast hc
  exact hc'.trans hb

/-- The same estimate over the actual unitriangular matrix sample space. -/
theorem matrix_short_reach_separation [Finite K] (z : OddFlag K k)
    (hne : z ≠ basisOdd K k (standardBasis K k)) (hq : 2 ≤ Nat.card K) :
    (Nat.card {M : UpperUnitriangular K (2*k+1) //
      ShortOddReach K k z (matrixWitness K k M)} : ℚ) ≤
      (1/(Nat.card K:ℚ)+1/((Nat.card K:ℚ)-1)) * Nat.card (UpperUnitriangular K (2*k+1)) := by
  have hb := sampled_short_reach_separation K k z hne hq
  have he := Nat.card_congr ((columnsEquivUpper K (2*k+1)).subtypeEquivOfSubtype
    (p := fun M ↦ ShortOddReach K k z (matrixWitness K k M)))
  rw [he, Nat.card_congr (columnsEquivUpper K (2*k+1))] at hb
  exact hb

/-- The separation lemma for the actual finite witness family. Every rival
odd flag captures at most `(1/q + 1/(q-1))` of the witnesses. All geometric
counting and uniformity estimates used here have been proved above. -/
theorem witness_family_separation [Fintype K] (z : OddFlag K k)
    (hne : z ≠ basisOdd K k (standardBasis K k)) (hq : 2 ≤ Nat.card K) :
    (Nat.card {F : witnessFamily K k // ShortOddReach K k z F.val} : ℚ) ≤
      (1/(Nat.card K:ℚ)+1/((Nat.card K:ℚ)-1)) * Nat.card (witnessFamily K k) := by
  apply witness_ratio_transfer K k (fun F ↦ ShortOddReach K k z F.val)
    (1/(Nat.card K:ℚ)+1/((Nat.card K:ℚ)-1))
  exact matrix_short_reach_separation K k z hne hq

/-- A coordinate-flag formulation convenient for transport to arbitrary
adapted bases. -/
theorem coordinate_witness_family_separation [Fintype K] (z : OddFlag K k)
    (hne : z ≠ coordinateOdd K k) (hq : 2 ≤ Nat.card K) :
    (Nat.card {F : witnessFamily K k // ShortOddReach K k z F.val} : ℚ) ≤
      (1/(Nat.card K:ℚ)+1/((Nat.card K:ℚ)-1)) * Nat.card (witnessFamily K k) := by
  apply witness_family_separation K k z _ hq
  simpa [standardBasis, basisOdd_standard_eq_coordinateOdd] using hne

#print axioms witness_family_separation
#print axioms sampled_subspace_separation
#print axioms matrix_short_reach_separation

end UnboundedSSE.Geometry.Separation
