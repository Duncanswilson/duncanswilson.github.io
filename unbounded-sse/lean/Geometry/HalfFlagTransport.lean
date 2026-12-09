import Geometry.WitnessCoordinates
import Geometry.SwapGeometry

noncomputable section
namespace UnboundedSSE.Geometry
open Module

variable (K : Type*) [Field K] (k : ℕ)

def mapHalfFlag (e : Ambient K k ≃ₗ[K] Ambient K k) {ε : ℕ}
    (P : HalfFlag K k ε) : HalfFlag K k ε where
  subspace i := (P.subspace i).map e.toLinearMap
  monotone_subspace := by
    intro i j hij
    exact Submodule.map_mono (P.monotone_subspace hij)
  finrank_subspace i := (e.submoduleMap (P.subspace i)).finrank_eq.symm.trans
    (P.finrank_subspace i)

@[simp] theorem mapHalfFlag_subspace (e : Ambient K k ≃ₗ[K] Ambient K k)
    {ε : ℕ} (P : HalfFlag K k ε) (i : Fin k) :
    (mapHalfFlag K k e P).subspace i = (P.subspace i).map e.toLinearMap := rfl

@[simp] theorem mapHalfFlag_symm_map (e : Ambient K k ≃ₗ[K] Ambient K k)
    {ε : ℕ} (P : HalfFlag K k ε) : mapHalfFlag K k e.symm (mapHalfFlag K k e P) = P := by
  apply HalfFlag.ext K k
  intro i
  ext x
  simp only [mapHalfFlag_subspace, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
    LinearEquiv.symm_apply_apply]

@[simp] theorem mapHalfFlag_map_symm (e : Ambient K k ≃ₗ[K] Ambient K k)
    {ε : ℕ} (P : HalfFlag K k ε) : mapHalfFlag K k e (mapHalfFlag K k e.symm P) = P := by
  simpa using mapHalfFlag_symm_map K k e.symm P

def mapHalfFlagEquiv (e : Ambient K k ≃ₗ[K] Ambient K k) (ε : ℕ) :
    HalfFlag K k ε ≃ HalfFlag K k ε where
  toFun := mapHalfFlag K k e
  invFun := mapHalfFlag K k e.symm
  left_inv := mapHalfFlag_symm_map K k e
  right_inv := mapHalfFlag_map_symm K k e

theorem mapHalfFlag_injective (e : Ambient K k ≃ₗ[K] Ambient K k) {ε : ℕ} :
    Function.Injective (mapHalfFlag K k e (ε := ε)) := (mapHalfFlagEquiv K k e ε).injective

theorem compatible_map (e : Ambient K k ≃ₗ[K] Ambient K k)
    {P : EvenFlag K k} {Q : OddFlag K k} (h : Compatible K k P Q) :
    Compatible K k (mapHalfFlag K k e P) (mapHalfFlag K k e Q) := by
  constructor
  · intro i; exact Submodule.map_mono (h.1 i)
  · intro i j hij; exact Submodule.map_mono (h.2 i j hij)

theorem compatible_map_iff (e : Ambient K k ≃ₗ[K] Ambient K k)
    (P : EvenFlag K k) (Q : OddFlag K k) :
    Compatible K k (mapHalfFlag K k e P) (mapHalfFlag K k e Q) ↔ Compatible K k P Q := by
  constructor
  · intro h; simpa using compatible_map K k e.symm h
  · exact compatible_map K k e

def mapIncidenceVertex (e : Ambient K k ≃ₗ[K] Ambient K k) :
    IncidenceVertex K k → IncidenceVertex K k :=
  Sum.map (mapHalfFlag K k e) (mapHalfFlag K k e)

@[simp] theorem mapIncidenceVertex_symm_map (e : Ambient K k ≃ₗ[K] Ambient K k)
    (x : IncidenceVertex K k) :
    mapIncidenceVertex K k e.symm (mapIncidenceVertex K k e x) = x := by
  cases x <;> simp [mapIncidenceVertex]

def incidenceHom (e : Ambient K k ≃ₗ[K] Ambient K k) :
    incidenceGraph K k →g incidenceGraph K k where
  toFun := mapIncidenceVertex K k e
  map_rel' := by
    intro x y h
    cases x <;> cases y
    · exact False.elim h
    · exact compatible_map K k e h
    · exact compatible_map K k e h
    · exact False.elim h

theorem incidence_reach_map_iff (e : Ambient K k ≃ₗ[K] Ambient K k)
    (z : OddFlag K k) (X : EvenFlag K k) (m : ℕ) :
    (∃ p : (incidenceGraph K k).Walk (.inr (mapHalfFlag K k e z))
      (.inl (mapHalfFlag K k e X)), p.length ≤ m) ↔
    (∃ p : (incidenceGraph K k).Walk (.inr z) (.inl X), p.length ≤ m) := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨(p.map (incidenceHom K k e.symm)).copy ?_ ?_, ?_⟩
    · simp [incidenceHom, mapIncidenceVertex]
    · simp [incidenceHom, mapIncidenceVertex]
    · simpa only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map] using hp
  · rintro ⟨p, hp⟩
    refine ⟨p.map (incidenceHom K k e), ?_⟩
    exact (SimpleGraph.Walk.length_map (incidenceHom K k e) p).le.trans hp

@[simp] theorem mapHalfFlag_basisEven (e : Ambient K k ≃ₗ[K] Ambient K k)
    (b : Basis (Fin (2*k+1)) K (Ambient K k)) :
    mapHalfFlag K k e (basisEven K k b) = basisEven K k (b.map e) := by
  apply HalfFlag.ext K k
  intro i
  exact basisSpan_map K k b e _

@[simp] theorem mapHalfFlag_basisOdd (e : Ambient K k ≃ₗ[K] Ambient K k)
    (b : Basis (Fin (2*k+1)) K (Ambient K k)) :
    mapHalfFlag K k e (basisOdd K k b) = basisOdd K k (b.map e) := by
  apply HalfFlag.ext K k
  intro i
  exact basisSpan_map K k b e _

@[simp] theorem mapHalfFlag_witnessFlag (e : Ambient K k ≃ₗ[K] Ambient K k)
    (b : Basis (Fin (2*k+1)) K (Ambient K k)) :
    mapHalfFlag K k e (witnessFlag K k b) = witnessFlag K k (b.map e) := by
  apply HalfFlag.ext K k
  intro i
  exact basisSpan_map K k b e _

def basisChange (b : Basis (Fin (2*k+1)) K (Ambient K k)) :
    Ambient K k ≃ₗ[K] Ambient K k :=
  (Pi.basisFun K (Fin (2*k+1))).equiv b (Equiv.refl _)

@[simp] theorem standard_map_basisChange (b : Basis (Fin (2*k+1)) K (Ambient K k)) :
    (Pi.basisFun K (Fin (2*k+1))).map (basisChange K k b) = b := by
  apply DFunLike.ext
  intro i
  simp [basisChange]

variable [Finite K]
local instance halfTransportFlagFintype : Fintype (EvenFlag K k) := Fintype.ofFinite _
local instance halfTransportPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

theorem mem_shortOddReach_map_iff (e : Ambient K k ≃ₗ[K] Ambient K k)
    (z : OddFlag K k) (X : EvenFlag K k) :
    mapHalfFlag K k e X ∈ shortOddReach K k (mapHalfFlag K k e z) ↔
      X ∈ shortOddReach K k z := by
  simpa only [mem_shortOddReach] using incidence_reach_map_iff K k e z X (2*k-1)

/-- Both witness cardinalities and overlap cardinalities are preserved by
an arbitrary change of coordinates. This concerns incidence, not polarity. -/
theorem card_image_inter_shortOddReach (e : Ambient K k ≃ₗ[K] Ambient K k)
    (W : Finset (EvenFlag K k)) (z : OddFlag K k) :
    ((W.image (mapHalfFlag K k e)) ∩ shortOddReach K k z).card =
      (W ∩ shortOddReach K k (mapHalfFlag K k e.symm z)).card := by
  have he : (W.image (mapHalfFlag K k e)) ∩ shortOddReach K k z =
      (W ∩ shortOddReach K k (mapHalfFlag K k e.symm z)).image (mapHalfFlag K k e) := by
    ext X
    constructor
    · intro hx
      obtain ⟨hW, hz⟩ := Finset.mem_inter.mp hx
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hW
      apply Finset.mem_image.mpr
      refine ⟨Y, Finset.mem_inter.mpr ⟨hY, ?_⟩, rfl⟩
      have hh := (mem_shortOddReach_map_iff K k e (mapHalfFlag K k e.symm z) Y)
      simpa using hh.mp (by simpa using hz)
    · intro hx
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hW, hz⟩ := Finset.mem_inter.mp hY
      refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨Y, hW, rfl⟩, ?_⟩
      have hh := (mem_shortOddReach_map_iff K k e (mapHalfFlag K k e.symm z) Y).mpr hz
      simpa using hh
  rw [he]
  exact Finset.card_image_of_injective _ (mapHalfFlag_injective K k e)

end UnboundedSSE.Geometry

#print axioms UnboundedSSE.Geometry.incidence_reach_map_iff
#print axioms UnboundedSSE.Geometry.card_image_inter_shortOddReach
