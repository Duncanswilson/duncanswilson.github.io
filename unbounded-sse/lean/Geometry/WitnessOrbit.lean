import Geometry.WitnessCount

noncomputable section

namespace UnboundedSSE.Geometry.WitnessCount

variable (K : Type*) [Field K] (n : ℕ)

/-- The actual coordinate subspace with allowed support C. -/
def coordinateSupport (C : Set (Fin n)) : Submodule K (Fin n → K) where
  carrier := {v | ∀ i, i ∉ C → v i = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i hi; simp [hx i hi, hy i hi]
  smul_mem' := by intro a x hx i hi; simp [hx i hi]

theorem mem_coordinateSupport (C : Set (Fin n)) (v : Fin n → K) :
    v ∈ coordinateSupport K n C ↔ ∀ i, i ∉ C → v i = 0 := Iff.rfl

theorem single_mem_coordinateSupport (C : Set (Fin n)) {j : Fin n} (hj : j ∈ C) :
    Pi.single j (1:K) ∈ coordinateSupport K n C := by
  intro i hi
  have hij : i ≠ j := by intro h; subst i; exact hi hj
  simp [Pi.single_eq_of_ne hij]

theorem map_coordinateSupport_le_iff (M : Matrix (Fin n) (Fin n) K)
    (C : Set (Fin n)) :
    (coordinateSupport K n C).map M.mulVecLin ≤ coordinateSupport K n C ↔
      ∀ i j, i ∉ C → j ∈ C → M i j = 0 := by
  constructor
  · intro h i j hi hj
    have hm := h (Submodule.mem_map_of_mem (single_mem_coordinateSupport K n C hj))
    have hz := hm i hi
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using hz
  · intro h v hv
    obtain ⟨x,hx,rfl⟩ := hv
    intro i hi
    change ∑ j, M i j * x j = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ C
    · simp [h i j hi hj]
    · simp [hx j hj]

def Matrix.toLinearEquivOfUnit (M : Matrix (Fin n) (Fin n) K) (hM : IsUnit M) :
    (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  LinearEquiv.ofBijective M.mulVecLin
    ((LinearMap.injective_iff_surjective).mp
      (Matrix.mulVec_injective_iff_isUnit.mpr hM) |> fun hs ↦
        ⟨Matrix.mulVec_injective_iff_isUnit.mpr hM, hs⟩)

@[simp] theorem Matrix.toLinearEquivOfUnit_apply (M : Matrix (Fin n) (Fin n) K)
    (hM : IsUnit M) (v : Fin n → K) :
    Matrix.toLinearEquivOfUnit K n M hM v = M.mulVecLin v := rfl

theorem map_coordinateSupport_eq_iff (M : Matrix (Fin n) (Fin n) K)
    (hM : IsUnit M) (C : Set (Fin n)) :
    (coordinateSupport K n C).map M.mulVecLin = coordinateSupport K n C ↔
      ∀ i j, i ∉ C → j ∈ C → M i j = 0 := by
  constructor
  · intro h
    exact (map_coordinateSupport_le_iff K n M C).mp h.le
  · intro h
    apply Submodule.eq_of_le_of_finrank_eq
      ((map_coordinateSupport_le_iff K n M C).mpr h)
    exact (Matrix.toLinearEquivOfUnit K n M hM).finrank_map_eq _

/-- The free matrix positions preserving every coordinate subspace in a family. -/
def FamilyAllowed {ι : Type*} (C : ι → Set (Fin n)) (i j : Fin n) : Prop :=
  i < j ∧ ∀ h, j ∈ C h → i ∈ C h

theorem upper_preserves_family_iff {ι : Type*} (C : ι → Set (Fin n))
    (M : UpperUnitriangular K n) :
    (∀ h, (coordinateSupport K n (C h)).map M.val.mulVecLin =
      coordinateSupport K n (C h)) ↔
    ∀ i j, ¬FamilyAllowed n C i j → M.val i j = if i=j then 1 else 0 := by
  have hunit : IsUnit M.val := pattern_isUnit K n _ (fun _ _ h ↦ h) M
  constructor
  · intro h i j hij
    by_cases hlt : i<j
    · have hn : ¬∀ h, j ∈ C h → i ∈ C h := by
        intro hh
        exact hij ⟨hlt,hh⟩
      push Not at hn
      obtain ⟨a,hj,hi⟩ := hn
      have hz := (map_coordinateSupport_eq_iff K n M.val hunit (C a)).mp (h a) i j hi hj
      simpa [ne_of_lt hlt] using hz
    · exact M.property i j hlt
  · intro h a
    apply (map_coordinateSupport_eq_iff K n M.val hunit (C a)).mpr
    intro i j hi hj
    have hn : ¬FamilyAllowed n C i j := fun hh ↦ hi (hh.2 a hj)
    have hij : i ≠ j := by intro he; subst i; exact hi hj
    simpa [hij] using h i j hn

def UpperProperty (M : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j, ¬i<j → M i j = if i=j then 1 else 0

theorem upperProperty_one : UpperProperty K n 1 := by
  intro i j _
  simp [Matrix.one_apply]

theorem upperProperty_mul {M N : Matrix (Fin n) (Fin n) K}
    (hM : UpperProperty K n M) (hN : UpperProperty K n N) :
    UpperProperty K n (M*N) := by
  intro i j hij
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hM i i (by simp), hN i j hij]
    simp
  · intro a _ hai
    by_cases hai' : a < i
    · rw [hM i a (by omega)]
      simp [ne_of_gt hai']
    · have hja : j < a := by omega
      rw [hN a j (by omega)]
      simp [ne_of_gt hja]
  · simp

theorem upperProperty_inv (g : Matrix.GeneralLinearGroup (Fin n) K)
    (hg : UpperProperty K n g.val) : UpperProperty K n g.inv := by
  let := g.invertible
  have ht : g.val.IsUpperTriangular :=
    pattern_isUpperTriangular K n _ (fun _ _ h ↦ h) ⟨g.val,hg⟩
  have hit : g.inv.IsUpperTriangular := by
    change ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K).IsUpperTriangular
    rw [Matrix.GeneralLinearGroup.coe_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular ht
  intro i j hij
  by_cases he : i=j
  · subst j
    have hm : (g.val * g.inv) i i = 1 := by rw [g.val_inv]; simp
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at hm
    · simpa [hg i i (by simp)] using hm
    · intro a _ hai
      by_cases hai' : a < i
      · rw [hg i a (by omega)]
        simp [ne_of_gt hai']
      · have hia : i < a := by omega
        rw [hit hia]
        simp
    · simp
  · have hji : j < i := by omega
    simpa [he] using hit hji

/-- The actual group of upper unitriangular matrices. -/
def upperGroup : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) where
  carrier := {g | UpperProperty K n g.val}
  one_mem' := upperProperty_one K n
  mul_mem' := fun hx hy ↦ upperProperty_mul K n hx hy
  inv_mem' := fun hx ↦ upperProperty_inv K n _ hx

/-- The matrix subtype and the group subtype have the same elements. -/
def upperGroupEquiv : upperGroup K n ≃ UpperUnitriangular K n where
  toFun g := ⟨g.val.val,g.property⟩
  invFun M := ⟨(pattern_isUnit K n _ (fun _ _ h ↦ h) M).unit,
    by
      change UpperProperty K n _
      simpa [UpperProperty] using M.property⟩
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    simp
  right_inv M := by
    apply Subtype.ext
    simp

@[simp] theorem upperGroupEquiv_symm_val (M : UpperUnitriangular K n) :
    ((upperGroupEquiv K n).symm M).val.val = M.val := by
  exact IsUnit.unit_spec _

instance [Fintype K] : Fintype (upperGroup K n) :=
  Fintype.ofEquiv (UpperUnitriangular K n) (upperGroupEquiv K n).symm

theorem card_upperGroup [Fintype K] :
    Fintype.card (upperGroup K n) = Fintype.card K ^ n.choose 2 := by
  rw [Fintype.card_congr (upperGroupEquiv K n), card_upperUnitriangular]

def upperLinearEquiv (g : upperGroup K n) : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  (Matrix.GeneralLinearGroup.toLin g.val).toLinearEquiv

@[simp]
theorem upperLinearEquiv_apply (g : upperGroup K n) (v : Fin n → K) :
    upperLinearEquiv K n g v = g.val.val.mulVecLin v := rfl

instance upperFamilyAction (ι : Type*) : MulAction (upperGroup K n)
    (ι → Submodule K (Fin n → K)) where
  smul g F h := (F h).map (upperLinearEquiv K n g).toLinearMap
  one_smul F := by
    funext h
    change (F h).map (1 : Matrix (Fin n) (Fin n) K).mulVecLin = F h
    rw [Matrix.mulVecLin_one, Submodule.map_id]
  mul_smul g f F := by
    funext h
    change (F h).map (g.val.val * f.val.val).mulVecLin =
      ((F h).map f.val.val.mulVecLin).map g.val.val.mulVecLin
    rw [Matrix.mulVecLin_mul, Submodule.map_comp]

def coordinateFamily {ι : Type*} (C : ι → Set (Fin n)) :
    ι → Submodule K (Fin n → K) := fun h ↦ coordinateSupport K n (C h)

def familyStabilizerEquiv {ι : Type*} (C : ι → Set (Fin n)) :
    MulAction.stabilizer (upperGroup K n) (coordinateFamily K n C) ≃
      PatternMatrix K n (FamilyAllowed n C) where
  toFun g := ⟨g.val.val.val, by
    apply (upper_preserves_family_iff K n C (upperGroupEquiv K n g.val)).mp
    intro h
    exact congrFun g.property h⟩
  invFun M := by
    let U : UpperUnitriangular K n := ⟨M.val, fun i j h ↦
      M.property i j (fun hh ↦ h hh.1)⟩
    refine ⟨(upperGroupEquiv K n).symm U, ?_⟩
    change ((upperGroupEquiv K n).symm U) • coordinateFamily K n C = _
    funext h
    change (coordinateSupport K n (C h)).map
      (((upperGroupEquiv K n).symm U).val.val).mulVecLin = coordinateSupport K n (C h)
    rw [upperGroupEquiv_symm_val]
    have hp := (upper_preserves_family_iff K n C U).mpr M.property h
    exact hp
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    exact upperGroupEquiv_symm_val K n _
  right_inv M := by
    apply Subtype.ext
    change ((upperGroupEquiv K n).symm
      (⟨M.val, fun i j h ↦ M.property i j (fun hh ↦ h hh.1)⟩ : UpperUnitriangular K n)).val.val = M.val
    exact upperGroupEquiv_symm_val K n _

instance [Fintype K] {ι : Type*} (C : ι → Set (Fin n)) :
    Fintype (MulAction.stabilizer (upperGroup K n) (coordinateFamily K n C)) :=
  Fintype.ofFinite _

theorem card_familyStabilizer [Fintype K] {ι : Type*}
    (C : ι → Set (Fin n)) [DecidableRel (FamilyAllowed n C)] :
    Fintype.card (MulAction.stabilizer (upperGroup K n) (coordinateFamily K n C)) =
      Fintype.card K ^ Fintype.card {p : Fin n × Fin n // FamilyAllowed n C p.1 p.2} := by
  rw [Fintype.card_congr (familyStabilizerEquiv K n C), card_patternMatrix]

instance [Fintype K] {ι : Type*} (C : ι → Set (Fin n)) :
    Fintype (MulAction.orbit (upperGroup K n) (coordinateFamily K n C)) :=
  (Finite.finite_mulAction_orbit (M := upperGroup K n) (coordinateFamily K n C)).fintype

theorem card_familyOrbit_mul [Fintype K] {ι : Type*}
    (C : ι → Set (Fin n)) [DecidableRel (FamilyAllowed n C)] :
    Fintype.card (MulAction.orbit (upperGroup K n) (coordinateFamily K n C)) *
      Fintype.card K ^ Fintype.card {p : Fin n × Fin n // FamilyAllowed n C p.1 p.2} =
      Fintype.card K ^ n.choose 2 := by
  rw [← card_familyStabilizer K n C, ← card_upperGroup K n]
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group _ _

theorem card_familyAllowed_le {ι : Type*} (C : ι → Set (Fin n))
    [DecidableRel (FamilyAllowed n C)] :
    Fintype.card {p : Fin n × Fin n // FamilyAllowed n C p.1 p.2} ≤ n.choose 2 := by
  have h := Fintype.card_le_of_injective
    (fun p : {p : Fin n × Fin n // FamilyAllowed n C p.1 p.2} ↦
      (⟨p.val,p.property.1⟩ : {p : Fin n × Fin n // p.1 < p.2}))
    (by
      intro x y h
      apply Subtype.ext
      exact congrArg (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦ p.val) h)
  have hc : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
    rw [Fintype.card_subtype]
    simpa using Fintype.card_product_filter_lt (α := Fin n)
  rwa [hc] at h

theorem card_familyOrbit [Fintype K] {ι : Type*}
    (C : ι → Set (Fin n)) [DecidableRel (FamilyAllowed n C)] :
    Fintype.card (MulAction.orbit (upperGroup K n) (coordinateFamily K n C)) =
      Fintype.card K ^ (n.choose 2 -
        Fintype.card {p : Fin n × Fin n // FamilyAllowed n C p.1 p.2}) := by
  have hs := card_familyAllowed_le n C
  have hp : 0 < Fintype.card K ^
      Fintype.card {p : Fin n × Fin n // FamilyAllowed n C p.1 p.2} := by positivity
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [card_familyOrbit_mul, ← pow_add, Nat.sub_add_cancel hs]

def witnessCoordinateSets (k : ℕ) : Fin k → Set (Fin (2*k+1)) :=
  fun h ↦ {j | InWitnessSet k h j}

instance (k : ℕ) : DecidableRel (FamilyAllowed (2*k+1) (witnessCoordinateSets k)) :=
  fun i j ↦ inferInstanceAs (Decidable (Permitted k i j))

theorem card_witnessCoordinateOrbit [Fintype K] (k : ℕ) :
    Fintype.card (MulAction.orbit (upperGroup K (2*k+1))
      (coordinateFamily K (2*k+1) (witnessCoordinateSets k))) =
      Fintype.card K ^ (2*k^2-k) := by
  rw [card_familyOrbit]
  have hc : Fintype.card {p : Fin (2*k+1) × Fin (2*k+1) //
      FamilyAllowed (2*k+1) (witnessCoordinateSets k) p.1 p.2} = 2*k :=
    card_allowedEntry k
  rw [hc]
  congr 1
  rw [Nat.choose_two_right]
  have he : (2*k+1)*(2*k+1-1) = 2*(2*k^2+k) := by
    simp only [Nat.add_sub_cancel]
    ring
  rw [he]
  have hk : k ≤ 2*k^2 := by nlinarith
  omega

def upperBasis (M : UpperUnitriangular K n) : Module.Basis (Fin n) K (Fin n → K) :=
  (Pi.basisFun K (Fin n)).map (Matrix.toLinearEquivOfUnit K n M.val
    (pattern_isUnit K n _ (fun _ _ h ↦ h) M))

@[simp] theorem upperBasis_apply (M : UpperUnitriangular K n) (j i : Fin n) :
    upperBasis K n M j i = M.val i j := by
  simp only [upperBasis, Module.Basis.map_apply, Pi.basisFun_apply,
    Matrix.toLinearEquivOfUnit_apply]
  simp

end UnboundedSSE.Geometry.WitnessCount
