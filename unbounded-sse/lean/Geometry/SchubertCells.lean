import Geometry.SchubertCover
import Geometry.WitnessOrbit
import Geometry.CoordinateSupportLemmas

/-! # Exact unitriangular permutation-cell cardinalities -/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace UnboundedSSE.Geometry.SchubertCells

open Module DegreeDiameter Equiv WitnessCount PermutationInversions

variable (K : Type*) [Field K] (n : ℕ)

def permutationSets (w : Perm (Fin n)) (r : Fin (n+1)) : Set (Fin n) :=
  {j | (w.symm j).val < r.val}

theorem permutationSets_eq_prefix (w : Perm (Fin n)) (r : Fin (n+1)) :
    permutationSets n w r = PrefixSet w r := by
  ext j
  constructor
  · intro h
    exact ⟨w.symm j,h,w.apply_symm_apply j⟩
  · rintro ⟨i,hi,rfl⟩
    change i.val < r.val at hi
    simpa [permutationSets] using hi

theorem familyAllowed_permutation_iff (w : Perm (Fin n)) (i j : Fin n) :
    FamilyAllowed n (permutationSets n w) i j ↔ i < j ∧ w.symm i < w.symm j := by
  constructor
  · rintro ⟨hij,h⟩
    refine ⟨hij, ?_⟩
    have hj : j ∈ permutationSets n w (w.symm j).succ := by
      simp [permutationSets]
    have hi := h (w.symm j).succ hj
    change (w.symm i).val < (w.symm j).val + 1 at hi
    have hn : (w.symm i).val ≠ (w.symm j).val := by
      intro he
      exact (ne_of_lt hij) (w.symm.injective (Fin.ext he))
    change (w.symm i).val < (w.symm j).val
    omega
  · rintro ⟨hij,hij'⟩
    refine ⟨hij, ?_⟩
    intro r hr
    change (w.symm j).val < r.val at hr
    exact Nat.lt_trans hij' hr

def allowedEquiv (w : Perm (Fin n)) :
    {p : Fin n × Fin n // p.1 < p.2 ∧ w p.1 < w p.2} ≃
      {p : Fin n × Fin n // FamilyAllowed n (permutationSets n w) p.1 p.2} where
  toFun p := ⟨(w p.val.1,w p.val.2), by
    apply (familyAllowed_permutation_iff n w _ _).2
    simpa using ⟨p.property.2,p.property.1⟩⟩
  invFun p := ⟨(w.symm p.val.1,w.symm p.val.2), by
    have h := (familyAllowed_permutation_iff n w _ _).1 p.property
    simpa using ⟨h.2,h.1⟩⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv p := by apply Subtype.ext; simp

theorem card_permutation_allowed (w : Perm (Fin n)) :
    Fintype.card {p : Fin n × Fin n //
      FamilyAllowed n (permutationSets n w) p.1 p.2} = deficit w := by
  classical
  rw [← Fintype.card_congr (allowedEquiv n w), deficit_eq_pairNoninversions]
  simp only [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, pairNoninversions]

theorem inversions_add_deficit_eq_choose (w : Perm (Fin n)) :
    inversions w + deficit w = n.choose 2 := by
  rw [inversions_add_deficit, Nat.choose_two_right]
  simpa only [Finset.sum_range] using Finset.sum_range_id n

def cellFamily (w : Perm (Fin n)) :=
  MulAction.orbit (upperGroup K n) (coordinateFamily K n (permutationSets n w))

instance [Fintype K] (w : Perm (Fin n)) : Fintype (cellFamily K n w) :=
  inferInstanceAs (Fintype (MulAction.orbit (upperGroup K n)
    (coordinateFamily K n (permutationSets n w))))

/-- The Schubert cell indexed by `w` has exactly `q^(inversions w)` elements. -/
theorem card_cellFamily [Fintype K] (w : Perm (Fin n)) :
    Fintype.card (cellFamily K n w) = Fintype.card K ^ inversions w := by
  classical
  have h := card_familyOrbit_mul K n (permutationSets n w)
  rw [card_permutation_allowed, ← inversions_add_deficit_eq_choose n w, pow_add] at h
  have hp : 0 < Fintype.card K ^ deficit w := by positivity
  exact Nat.eq_of_mul_eq_mul_right hp h

theorem upper_map_coordinateSupport (M : UpperUnitriangular K n) (C : Set (Fin n)) :
    (coordinateSupport K n C).map M.val.mulVecLin =
      Submodule.span K (upperBasis K n M '' C) := by
  rw [coordinateSupport_eq_span, Submodule.map_span, Set.image_image]
  congr 2

/-- Every complete flag belongs to one of the actual unitriangular cells. -/
theorem exists_cellFamily (F : CompleteFlag K (Fin n → K) n) :
    ∃ w : Perm (Fin n), F.space ∈ cellFamily K n w := by
  obtain ⟨b,w,hu,hd,hF⟩ := SchubertCover.exists_unitriangular_basis K n F
  let M : UpperUnitriangular K n := ⟨fun i j => b j i, by
    intro i j hij
    by_cases he : i = j
    · subst j; simpa using hd i
    · have hji : j < i := by omega
      simpa [he] using hu i j hji⟩
  have hMb : upperBasis K n M = b := by
    apply DFunLike.ext
    intro j
    funext i
    exact upperBasis_apply K n M j i
  refine ⟨w, ?_⟩
  change F.space ∈ MulAction.orbit (upperGroup K n)
    (coordinateFamily K n (permutationSets n w))
  apply MulAction.mem_orbit_iff.mpr
  refine ⟨(upperGroupEquiv K n).symm M, ?_⟩
  funext r
  change (coordinateSupport K n (permutationSets n w r)).map _ = F r
  have hm : (((upperGroupEquiv K n).symm M).val.val) = M.val := by
    exact congrArg Subtype.val ((upperGroupEquiv K n).apply_symm_apply M)
  change (coordinateSupport K n (permutationSets n w r)).map
    (((upperGroupEquiv K n).symm M).val.val).mulVecLin = F r
  rw [hm, upper_map_coordinateSupport, hMb, permutationSets_eq_prefix, hF,
    ofBasis_reindex_apply]

#print axioms card_cellFamily

end UnboundedSSE.Geometry.SchubertCells
