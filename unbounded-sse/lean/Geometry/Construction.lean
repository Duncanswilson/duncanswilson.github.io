import Geometry.HalfFlagTransport
import Geometry.WitnessFlagsOrbit
import Geometry.PrivateDestinations
import Geometry.AdaptedBasis
import Geometry.EquilibriumCriterion
import Geometry.WitnessSeparation

/-!
# Witness sets for each actual edge of the constructed graph

Coordinate witnesses are transported through an adapted basis. All resulting
sets consist of actual even flags and have the proved orbit cardinality.
-/

noncomputable section
namespace UnboundedSSE.Geometry
open Module WitnessCount

variable (K : Type*) [Field K] [Finite K] (k : ℕ)
local instance constructionFieldFintype : Fintype K := Fintype.ofFinite K
local instance constructionFlagFintype : Fintype (EvenFlag K k) := Fintype.ofFinite _
local instance constructionPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def coordinateWitnesses : Finset (EvenFlag K k) := (witnessFamily K k).toFinset

@[simp] theorem mem_coordinateWitnesses (X : EvenFlag K k) :
    X ∈ coordinateWitnesses K k ↔
      ∃ M : UpperUnitriangular K (2*k+1), matrixWitness K k M = X := by
  exact @Set.mem_toFinset _ (witnessFamily K k) _ X

theorem card_coordinateWitnesses :
    (coordinateWitnesses K k).card = (Nat.card K) ^ (2*k^2-k) := by
  simpa [coordinateWitnesses, Nat.card_eq_fintype_card] using card_witnessFamily K k

theorem coordinateWitnesses_separation (z : OddFlag K k) (hz : z ≠ coordinateOdd K k) :
    (((coordinateWitnesses K k) ∩ shortOddReach K k z).card : ℚ) ≤
      Quantitative.separationFraction (Nat.card K) * (Nat.card K) ^ (2*k^2-k) := by
  let e : {X : EvenFlag K k // X ∈ coordinateWitnesses K k ∩ shortOddReach K k z} ≃
      {F : witnessFamily K k // ShortOddReach K k z F.val} := {
    toFun := fun X => ⟨⟨X.val, by
      have h := (Finset.mem_inter.mp X.property).1
      simpa only [coordinateWitnesses, Set.mem_toFinset] using h⟩, by
        exact (mem_shortOddReach K k z X.val).mp (Finset.mem_inter.mp X.property).2⟩
    invFun := fun X => ⟨X.val.val, Finset.mem_inter.mpr ⟨by
      simpa only [coordinateWitnesses, Set.mem_toFinset] using X.val.property,
      (mem_shortOddReach K k z X.val.val).mpr X.property⟩⟩
    left_inv := fun X => Subtype.ext rfl
    right_inv := fun X => Subtype.ext (Subtype.ext rfl) }
  have hc : (coordinateWitnesses K k ∩ shortOddReach K k z).card =
      Nat.card {F : witnessFamily K k // ShortOddReach K k z F.val} := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_congr e
  have hfamily : Nat.card (witnessFamily K k) = (Nat.card K) ^ (2*k^2-k) := by
    simpa only [Nat.card_eq_fintype_card] using card_witnessFamily K k
  have hs := Separation.coordinate_witness_family_separation K k z hz (field_card_ge_two K)
  rw [hfamily] at hs
  rw [hc]
  simpa only [Quantitative.separationFraction, Nat.cast_pow] using hs

def basisWitnesses (b : Basis (Fin (2*k+1)) K (Ambient K k)) : Finset (EvenFlag K k) :=
  (coordinateWitnesses K k).image (mapHalfFlag K k (basisChange K k b))

theorem card_basisWitnesses (b : Basis (Fin (2*k+1)) K (Ambient K k)) :
    (basisWitnesses K k b).card = (Nat.card K) ^ (2*k^2-k) := by
  rw [basisWitnesses, Finset.card_image_of_injective _ (mapHalfFlag_injective K k _),
    card_coordinateWitnesses]

theorem basisWitnesses_separation (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (z : OddFlag K k) (hz : z ≠ basisOdd K k b) :
    (((basisWitnesses K k b) ∩ shortOddReach K k z).card : ℚ) ≤
      Quantitative.separationFraction (Nat.card K) * (Nat.card K) ^ (2*k^2-k) := by
  let e := basisChange K k b
  have hne : mapHalfFlag K k e.symm z ≠ coordinateOdd K k := by
    intro h
    have hh := congrArg (mapHalfFlag K k e) h
    rw [mapHalfFlag_map_symm] at hh
    rw [← basisOdd_standard_eq_coordinateOdd, mapHalfFlag_basisOdd] at hh
    simp only [e, standard_map_basisChange] at hh
    exact hz hh
  have hcard := card_image_inter_shortOddReach K k e (coordinateWitnesses K k) z
  change (((coordinateWitnesses K k).image (mapHalfFlag K k e) ∩ shortOddReach K k z).card : ℚ) ≤ _
  rw [hcard]
  exact coordinateWitnesses_separation K k _ hne

theorem basisWitnesses_private (hk : 0 < k)
    (b : Basis (Fin (2*k+1)) K (Ambient K k)) (a X : EvenFlag K k)
    (ha : starEven K k a = basisOdd K k b)
    (hX : X ∈ basisWitnesses K k b)
    (ho : X ∉ shortOddReach K k (starEven K k (basisEven K k b))) :
    PrivateDestination (foldedGraph K k) (basisEven K k b) a X (2*k) := by
  obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
  obtain ⟨M, rfl⟩ := (mem_coordinateWitnesses K k Y).mp hY
  let e := basisChange K k b
  let c := (upperBasis K (2*k+1) M).map e
  have he : basisEven K k c = basisEven K k b := by
    dsimp only [c]
    rw [← mapHalfFlag_basisEven, basisEven_upperBasis, mapHalfFlag_basisEven]
    simp [e]
  have hod : basisOdd K k c = basisOdd K k b := by
    dsimp only [c]
    rw [← mapHalfFlag_basisOdd, basisOdd_upperBasis, mapHalfFlag_basisOdd]
    simp [e]
  have hx : mapHalfFlag K k e (matrixWitness K k M) = witnessFlag K k c := by
    exact mapHalfFlag_witnessFlag K k e _
  have hn : ¬ ShortOddReach K k (starEven K k (basisEven K k c)) (witnessFlag K k c) := by
    change ¬ ∃ p : (incidenceGraph K k).Walk (.inr (starEven K k (basisEven K k c)))
      (.inl (witnessFlag K k c)), p.length ≤ 2*k-1
    rw [← mem_shortOddReach, he, ← hx]
    exact ho
  have hpriv := basis_witness_privateDestination K k hk (foldedGraph_connected K k)
    c a (by rw [hod]; exact ha) (foldedGraph_dist_le K k _ _) hn
  simpa only [he, ← hx] using hpriv

def edgeBasis (u a : EvenFlag K k) (h : (foldedGraph K k).Adj u a) :
    Basis (Fin (2*k+1)) K (Ambient K k) :=
  Classical.choose (compatible_exists_adapted_basis K k h.2)

omit [Finite K] in
theorem edgeBasis_even (u a : EvenFlag K k) (h : (foldedGraph K k).Adj u a) :
    basisEven K k (edgeBasis K k u a h) = u :=
  (Classical.choose_spec (compatible_exists_adapted_basis K k h.2)).1

omit [Finite K] in
theorem edgeBasis_odd (u a : EvenFlag K k) (h : (foldedGraph K k).Adj u a) :
    basisOdd K k (edgeBasis K k u a h) = starEven K k a :=
  (Classical.choose_spec (compatible_exists_adapted_basis K k h.2)).2

def edgeWitnesses (u a : EvenFlag K k) : Finset (EvenFlag K k) :=
  if h : (foldedGraph K k).Adj u a then basisWitnesses K k (edgeBasis K k u a h) else ∅

theorem card_edgeWitnesses (u a : EvenFlag K k) (h : (foldedGraph K k).Adj u a) :
    (edgeWitnesses K k u a).card = (Nat.card K) ^ (2*k^2-k) := by
  simp only [edgeWitnesses, dif_pos h]
  exact card_basisWitnesses K k _

theorem edgeWitnesses_private (hk : 0 < k) (u a : EvenFlag K k)
    (h : (foldedGraph K k).Adj u a) (X : EvenFlag K k)
    (hX : X ∈ edgeWitnesses K k u a)
    (ho : X ∉ shortOddReach K k (starEven K k u)) :
    PrivateDestination (foldedGraph K k) u a X (2*k) := by
  simp only [edgeWitnesses, dif_pos h] at hX
  have hh := basisWitnesses_private K k hk (edgeBasis K k u a h) a X
    (edgeBasis_odd K k u a h).symm hX (by simpa only [edgeBasis_even] using ho)
  simpa only [edgeBasis_even] using hh

theorem edgeWitnesses_separation (u a : EvenFlag K k)
    (h : (foldedGraph K k).Adj u a) (z : OddFlag K k)
    (hz : z ≠ starEven K k a) :
    (((edgeWitnesses K k u a) ∩ shortOddReach K k z).card : ℚ) ≤
      Quantitative.separationFraction (Nat.card K) * (Nat.card K) ^ (2*k^2-k) := by
  simp only [edgeWitnesses, dif_pos h]
  apply basisWitnesses_separation K k _ z
  simpa only [edgeBasis_odd] using hz

end UnboundedSSE.Geometry

#print axioms UnboundedSSE.Geometry.card_edgeWitnesses
#print axioms UnboundedSSE.Geometry.edgeWitnesses_private
#print axioms UnboundedSSE.Geometry.edgeWitnesses_separation
