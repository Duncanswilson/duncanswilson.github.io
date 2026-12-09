import Geometry.GraphOrder
import Geometry.AdaptedBasis
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Exact degree of the actual polarity-folded graph. -/

noncomputable section
namespace UnboundedSSE.Geometry
open Module

variable (K : Type*) [Field K] (k : ℕ)

abbrev UpstreamOddFlag :=
  DegreeDiameter.OddPartialFlag (K := K) (V := Ambient K k) (n := 2*k+1)

theorem fullOdd_eq_of_upstream_parts_eq (F H : FullFlag K k)
    (h : DegreeDiameter.PartialFlag.ofComplete 1 F =
      DegreeDiameter.PartialFlag.ofComplete 1 H) :
    fullOdd K k F = fullOdd K k H := by
  apply HalfFlag.ext K k
  intro i
  have hi := congrFun (congrArg Subtype.val h)
    (⟨2*i.val+1, by omega⟩ : Fin (2*k+2))
  simpa only [DegreeDiameter.PartialFlag.ofComplete_val,
    DegreeDiameter.flagPart, show (2*i.val+1)%2 = 1 by omega,
    show 1%2 = 1 by omega, if_pos rfl, ite_true, fullOdd] using hi

theorem upstream_parts_eq_of_fullOdd_eq (F H : FullFlag K k)
    (h : fullOdd K k F = fullOdd K k H) :
    DegreeDiameter.PartialFlag.ofComplete 1 F =
      DegreeDiameter.PartialFlag.ofComplete 1 H := by
  apply Subtype.ext
  funext r
  change (if r.val%2 = 1%2 then F r else ⊥) =
    (if r.val%2 = 1%2 then H r else ⊥)
  by_cases he : r.val%2 = 1
  · simp only [show 1%2 = 1 by omega, he, ↓reduceIte]
    by_cases hr : r.val = 2*k+1
    · have hz : r = Fin.last (2*k+1) := Fin.ext hr
      rw [hz, F.space_last, H.space_last]
    · let i : Fin k := ⟨r.val/2, by have := r.isLt; omega⟩
      have hi : 2*i.val+1 = r.val := by dsimp [i]; omega
      have hs := congrArg (fun Q : OddFlag K k ↦ Q.subspace i) h
      change F ⟨2*i.val+1, _⟩ = H ⟨2*i.val+1, _⟩ at hs
      have heq : (⟨2*i.val+1, by have := i.isLt; omega⟩ : Fin (2*k+2)) = r :=
        Fin.ext hi
      simpa only [heq] using hs
  · simp only [show 1%2 = 1 by omega, he, ↓reduceIte]

def evenNeighborOfOdd (Q : OddFlag K k) : EvenFlag K k :=
  starOdd K k (fullOdd K k (completeEven K k (starOdd K k Q)))

theorem evenNeighborOfOdd_compatible (Q : OddFlag K k) :
    Compatible K k (evenNeighborOfOdd K k Q) Q := by
  have h := compatible_polarity K k
    (compatible_full_parts K k (completeEven K k (starOdd K k Q)))
  simpa only [evenNeighborOfOdd, fullEven_completeEven, starEven_starOdd] using h

def completeOdd (Q : OddFlag K k) : FullFlag K k :=
  completePair K k (evenNeighborOfOdd_compatible K k Q)

@[simp] theorem fullOdd_completeOdd (Q : OddFlag K k) :
    fullOdd K k (completeOdd K k Q) = Q := fullOdd_completePair K k _

def toUpstreamOdd (Q : OddFlag K k) : UpstreamOddFlag K k :=
  DegreeDiameter.PartialFlag.ofComplete 1 (completeOdd K k Q)

def fromUpstreamOdd (Q : UpstreamOddFlag K k) : OddFlag K k :=
  fullOdd K k (Classical.choose Q.property)

theorem fromUpstreamOdd_ofComplete (F : FullFlag K k) :
    fromUpstreamOdd K k (DegreeDiameter.PartialFlag.ofComplete 1 F) =
      fullOdd K k F := by
  apply fullOdd_eq_of_upstream_parts_eq
  apply Subtype.ext
  exact Classical.choose_spec (DegreeDiameter.PartialFlag.ofComplete 1 F).property

theorem toUpstreamOdd_fullOdd (F : FullFlag K k) :
    toUpstreamOdd K k (fullOdd K k F) =
      DegreeDiameter.PartialFlag.ofComplete 1 F := by
  apply upstream_parts_eq_of_fullOdd_eq
  exact fullOdd_completeOdd K k _

def oddFlagEquivUpstream : OddFlag K k ≃ UpstreamOddFlag K k where
  toFun := toUpstreamOdd K k
  invFun := fromUpstreamOdd K k
  left_inv Q := by
    rw [toUpstreamOdd, fromUpstreamOdd_ofComplete, fullOdd_completeOdd]
  right_inv Q := by
    obtain ⟨F, hF⟩ := Q.property
    have hq : DegreeDiameter.PartialFlag.ofComplete 1 F = Q := Subtype.ext hF
    rw [← hq, fromUpstreamOdd_ofComplete, toUpstreamOdd_fullOdd]

theorem compatible_iff_upstream (P : EvenFlag K k) (Q : OddFlag K k) :
    Compatible K k P Q ↔
      DegreeDiameter.Compatible (toUpstreamEven K k P) (toUpstreamOdd K k Q) := by
  constructor
  · intro h
    refine ⟨completePair K k h, ?_, ?_⟩
    · rw [← toUpstreamEven_fullEven, fullEven_completePair]
    · rw [← toUpstreamOdd_fullOdd, fullOdd_completePair]
  · rintro ⟨F, hP, hQ⟩
    have hp : fullEven K k F = P := by
      apply (evenFlagEquivUpstream K k).injective
      change toUpstreamEven K k (fullEven K k F) = toUpstreamEven K k P
      rw [toUpstreamEven_fullEven]
      exact hP
    have hq : fullOdd K k F = Q := by
      apply (oddFlagEquivUpstream K k).injective
      change toUpstreamOdd K k (fullOdd K k F) = toUpstreamOdd K k Q
      rw [toUpstreamOdd_fullOdd]
      exact hQ
    simpa only [hp, hq] using compatible_full_parts K k F

def compatibleOddEquivUpstream (P : EvenFlag K k) :
    {Q : OddFlag K k // Compatible K k P Q} ≃
      {Q : UpstreamOddFlag K k // DegreeDiameter.Compatible (toUpstreamEven K k P) Q} where
  toFun Q := ⟨toUpstreamOdd K k Q.val, (compatible_iff_upstream K k P Q.val).mp Q.property⟩
  invFun Q := ⟨fromUpstreamOdd K k Q.val, by
    apply (compatible_iff_upstream K k P _).mpr
    have h := (oddFlagEquivUpstream K k).apply_symm_apply Q.val
    change toUpstreamOdd K k (fromUpstreamOdd K k Q.val) = Q.val at h
    rw [h]
    exact Q.property⟩
  left_inv Q := Subtype.ext ((oddFlagEquivUpstream K k).symm_apply_apply Q.val)
  right_inv Q := Subtype.ext ((oddFlagEquivUpstream K k).apply_symm_apply Q.val)

/-- Every actual even flag has precisely the stated number of compatible odd flags. -/
theorem natCard_compatible_odd [Finite K] (P : EvenFlag K k) :
    Nat.card {Q : OddFlag K k // Compatible K k P Q} = (Nat.card K+1)^k := by
  rw [Nat.card_congr (compatibleOddEquivUpstream K k P)]
  exact DegreeDiameter.natCard_odd_compatible_eq k _

def polarCompatibleEquiv (P : EvenFlag K k) :
    {A : EvenFlag K k // Compatible K k P (starEven K k A)} ≃
      {Q : OddFlag K k // Compatible K k P Q} where
  toFun A := ⟨starEven K k A.val, A.property⟩
  invFun Q := ⟨starOdd K k Q.val, by simpa using Q.property⟩
  left_inv A := Subtype.ext (starOdd_starEven K k A.val)
  right_inv Q := Subtype.ext (starEven_starOdd K k Q.val)

theorem natCard_polar_compatible [Finite K] (P : EvenFlag K k) :
    Nat.card {A : EvenFlag K k // Compatible K k P (starEven K k A)} =
      (Nat.card K+1)^k := by
  rw [Nat.card_congr (polarCompatibleEquiv K k P), natCard_compatible_odd]

/-- Removing the possible self-loop loses either zero or one neighbor. -/
theorem natCard_folded_neighbors_eq_or [Finite K] (P : EvenFlag K k) :
    Nat.card ((foldedGraph K k).neighborSet P) = (Nat.card K+1)^k ∨
      Nat.card ((foldedGraph K k).neighborSet P) = (Nat.card K+1)^k-1 := by
  classical
  let : Fintype (EvenFlag K k) := Fintype.ofFinite (EvenFlag K k)
  let C : Finset (EvenFlag K k) :=
    Finset.univ.filter (fun A ↦ Compatible K k P (starEven K k A))
  have hcard : C.card = (Nat.card K+1)^k := by
    have h := natCard_polar_compatible K k P
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, C] using h
  have hneigh : (foldedGraph K k).neighborFinset P = C.erase P := by
    ext A
    simp only [SimpleGraph.mem_neighborFinset, foldedGraph_adj_iff,
      Finset.mem_erase, C, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [ne_comm]
  have hcount : Nat.card ((foldedGraph K k).neighborSet P) = (C.erase P).card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree, hneigh]
  by_cases hp : P ∈ C
  · right
    rw [hcount, Finset.card_erase_of_mem hp, hcard]
  · left
    rw [hcount, Finset.erase_eq_of_notMem hp, hcard]

/-- The actual simple-graph degree has one of the two values stated in the note. -/
theorem foldedGraph_degree_eq_or [Finite K] (P : EvenFlag K k)
    [Fintype ((foldedGraph K k).neighborSet P)] :
    (foldedGraph K k).degree P = (Nat.card K+1)^k ∨
      (foldedGraph K k).degree P = (Nat.card K+1)^k-1 := by
  simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    using natCard_folded_neighbors_eq_or K k P

/-- Every actual vertex has at least two neighbors for `k >= 1`. -/
theorem natCard_folded_neighbors_ge_two [Finite K] (hk : 1 ≤ k)
    (P : EvenFlag K k) : 2 ≤ Nat.card ((foldedGraph K k).neighborSet P) := by
  have hq := field_card_ge_two K
  have hpow : Nat.card K+1 ≤ (Nat.card K+1)^k := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (show 0 < Nat.card K+1 by omega) hk)
  rcases natCard_folded_neighbors_eq_or K k P with h | h <;> omega

theorem foldedGraph_degree_ge_two [Finite K] (hk : 1 ≤ k)
    (P : EvenFlag K k) [Fintype ((foldedGraph K k).neighborSet P)] :
    2 ≤ (foldedGraph K k).degree P := by
  simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    using natCard_folded_neighbors_ge_two K k hk P

theorem foldedGraph_exists_neighbor [Finite K] (hk : 1 ≤ k) (P : EvenFlag K k) :
    ∃ A, (foldedGraph K k).Adj P A := by
  have hcard : 0 < Nat.card ((foldedGraph K k).neighborSet P) := by
    have := natCard_folded_neighbors_ge_two K k hk P
    omega
  have hn := (Nat.card_pos_iff.mp hcard).1
  obtain ⟨A, hA⟩ := hn
  exact ⟨A, hA⟩

#print axioms natCard_compatible_odd
#print axioms foldedGraph_degree_eq_or
#print axioms foldedGraph_exists_neighbor

end UnboundedSSE.Geometry
