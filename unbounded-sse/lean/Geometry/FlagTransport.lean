import Geometry.Gallery
import Geometry.SchubertCover

/-!
# Transporting full flags and galleries by linear equivalences

An arbitrary full flag can be carried to the standard coordinate flag. The
transport is a bijection on full flags and preserves each single-rank change,
so the number of gallery endpoints is independent of the chosen center.
-/

noncomputable section
namespace UnboundedSSE.Geometry

open Module DegreeDiameter

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {n : ℕ}

/-- Apply a linear equivalence to every subspace of a complete flag. -/
def mapFullFlag (e : V ≃ₗ[K] W) (F : CompleteFlag K V n) : CompleteFlag K W n where
  space r := (F r).map e.toLinearMap
  strictMono_space := by
    intro i j hij
    exact (Submodule.orderIsoMapComap e).strictMono (F.strictMono_space hij)
  finrank_space r := (e.submoduleMap (F r)).finrank_eq.symm.trans (F.finrank_space r)
  space_zero := by simp [F.space_zero]
  space_last := by
    rw [F.space_last, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective

@[simp]
theorem mapFullFlag_apply (e : V ≃ₗ[K] W) (F : CompleteFlag K V n) (r : Fin (n+1)) :
    mapFullFlag e F r = (F r).map e.toLinearMap := rfl

@[simp]
theorem mapFullFlag_symm_map (e : V ≃ₗ[K] W) (F : CompleteFlag K V n) :
    mapFullFlag e.symm (mapFullFlag e F) = F := by
  apply CompleteFlag.ext
  intro r
  apply Submodule.ext
  intro x
  simp only [mapFullFlag_apply, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
    LinearEquiv.symm_apply_apply]

@[simp]
theorem mapFullFlag_map_symm (e : V ≃ₗ[K] W) (F : CompleteFlag K W n) :
    mapFullFlag e (mapFullFlag e.symm F) = F := by
  simpa using mapFullFlag_symm_map e.symm F

/-- Linear equivalences give actual bijections between complete-flag types. -/
def mapFullFlagEquiv (e : V ≃ₗ[K] W) : CompleteFlag K V n ≃ CompleteFlag K W n where
  toFun := mapFullFlag e
  invFun := mapFullFlag e.symm
  left_inv := mapFullFlag_symm_map e
  right_inv := mapFullFlag_map_symm e

theorem SingleRankChange.map {F H : CompleteFlag K V n} (h : SingleRankChange F H)
    (e : V ≃ₗ[K] W) : SingleRankChange (mapFullFlag e F) (mapFullFlag e H) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_⟩
  intro s hs
  simp only [mapFullFlag_apply, hr s hs]

theorem Gallery.map {F H : CompleteFlag K V n} {m : ℕ} (h : Gallery F H m)
    (e : V ≃ₗ[K] W) : Gallery (mapFullFlag e F) (mapFullFlag e H) m := by
  induction h with
  | refl => exact .refl _
  | snoc h hs ih => exact .snoc ih (hs.map e)

theorem gallery_map_iff (e : V ≃ₗ[K] W) (F H : CompleteFlag K V n) (m : ℕ) :
    Gallery (mapFullFlag e F) (mapFullFlag e H) m ↔ Gallery F H m := by
  constructor
  · intro h
    simpa using h.map e.symm
  · exact fun h => h.map e

/-- Bijection between the endpoints of galleries of a fixed length. Equality
steps are already permitted by the definition of `SingleRankChange`. -/
def galleryEndpointEquiv (e : V ≃ₗ[K] W) (F : CompleteFlag K V n) (m : ℕ) :
    {H : CompleteFlag K V n // Gallery F H m} ≃
      {H : CompleteFlag K W n // Gallery (mapFullFlag e F) H m} where
  toFun H := ⟨mapFullFlag e H.val, H.property.map e⟩
  invFun H := ⟨mapFullFlag e.symm H.val, by simpa using H.property.map e.symm⟩
  left_inv H := by apply Subtype.ext; simp
  right_inv H := by apply Subtype.ext; simp

theorem card_gallery_map (e : V ≃ₗ[K] W) (F : CompleteFlag K V n) (m : ℕ) :
    Nat.card {H : CompleteFlag K V n // Gallery F H m} =
      Nat.card {H : CompleteFlag K W n // Gallery (mapFullFlag e F) H m} :=
  Nat.card_congr (galleryEndpointEquiv e F m)

theorem mapFullFlag_ofBasis (e : V ≃ₗ[K] W) (b : Basis (Fin n) K V) :
    mapFullFlag e (CompleteFlag.ofBasis b) = CompleteFlag.ofBasis (b.map e) := by
  apply CompleteFlag.ext
  intro r
  change (b.flag r).map e.toLinearMap = (b.map e).flag r
  simp only [Basis.flag, Submodule.map_span, Set.image_image, Basis.coe_map]
  rfl

variable (K) (n : ℕ)

/-- A basis adapted to an arbitrary full flag provides coordinates carrying it
to the standard flag. This is proved using the existing common-apartment theorem. -/
theorem exists_map_to_standard (F : CompleteFlag K (Fin n → K) n) :
    ∃ e : (Fin n → K) ≃ₗ[K] (Fin n → K),
      mapFullFlag e F = SchubertCover.standardFlag K n := by
  obtain ⟨b, _, hF, _⟩ := common_apartment K (Fin n → K) F F
  let c := Pi.basisFun K (Fin n)
  let e := b.equiv c (Equiv.refl _)
  refine ⟨e, ?_⟩
  rw [hF, mapFullFlag_ofBasis]
  have hb : b.map e = c := by
    apply DFunLike.ext
    intro i
    simp [e]
  rw [hb]
  rfl

/-- Gallery-ball cardinality is independent of the initial flag. -/
theorem card_gallery_eq_standard (F : CompleteFlag K (Fin n → K) n) (m : ℕ) :
    Nat.card {H : CompleteFlag K (Fin n → K) n // Gallery F H m} =
      Nat.card {H : CompleteFlag K (Fin n → K) n //
        Gallery (SchubertCover.standardFlag K n) H m} := by
  obtain ⟨e, he⟩ := exists_map_to_standard K n F
  simpa only [he] using card_gallery_map e F m

end UnboundedSSE.Geometry

#print axioms UnboundedSSE.Geometry.card_gallery_eq_standard
