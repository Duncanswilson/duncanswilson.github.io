import Geometry.SchubertCells
import Vendor.DegreeDiameter.FlagEnumeration
import Geometry.CellPosition
import Geometry.FlagTransport
import Geometry.WalkPadding
import Geometry.CompletionFibers

/-!
# The short-endpoint cell tail

The weighted inversion generating function bounds the total cardinality of
actual full-flag cells whose inversion deficit is at least a specified value.
The geometric gallery bound supplies that deficit for short incidence walks.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace UnboundedSSE.Geometry.EndpointCount

open Equiv PermutationInversions SchubertCells
open DegreeDiameter

theorem cellWeight_identity {q n : ℕ} (hq : 0 < q) (w : Perm (Fin n)) :
    (q : ℚ) ^ inversions w =
      (q : ℚ) ^ n.choose 2 * (1/2 : ℚ)^deficit w * (2/(q : ℚ))^deficit w := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have hp : (q : ℚ)^n.choose 2 = (q : ℚ)^inversions w * (q : ℚ)^deficit w := by
    rw [← inversions_add_deficit_eq_choose n w, pow_add]
  have hd : (q : ℚ)^deficit w *
      ((1/2 : ℚ)^deficit w * (2/(q : ℚ))^deficit w) = 1 := by
    rw [← mul_pow, ← mul_pow]
    have hbase : (q : ℚ) * ((1/2 : ℚ) * (2/(q : ℚ))) = 1 := by
      field_simp
    rw [hbase, one_pow]
  rw [hp]
  calc
    (q : ℚ)^inversions w = (q : ℚ)^inversions w * 1 := by ring
    _ = (q : ℚ)^inversions w *
        ((q : ℚ)^deficit w * ((1/2 : ℚ)^deficit w * (2/(q : ℚ))^deficit w)) := by rw [hd]
    _ = _ := by ring

/-- The cell sum in the published short-walk estimate, with no assumed
generating-function bound. It is proved from actual permutations. -/
theorem cell_tail_bound {q n h : ℕ} (hq : 2 ≤ q) :
    (∑ w ∈ (Finset.univ.filter fun w : Perm (Fin n) => h ≤ deficit w),
      (q : ℚ)^inversions w) ≤
      2^n * (q : ℚ)^n.choose 2 * (2/(q : ℚ))^h := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℚ) < q := by positivity
  have hr0 : (0 : ℚ) ≤ 2/(q : ℚ) := by positivity
  have hr1 : 2/(q : ℚ) ≤ 1 := (div_le_one hqpos).2 hq'
  have hpoint (w : Perm (Fin n)) (hw : h ≤ deficit w) :
      (q : ℚ)^inversions w ≤
        ((q : ℚ)^n.choose 2 * (2/(q : ℚ))^h) * (1/2 : ℚ)^deficit w := by
    rw [cellWeight_identity (by omega : 0 < q)]
    have hpow := pow_le_pow_of_le_one hr0 hr1 hw
    have hm := mul_le_mul_of_nonneg_left hpow
      (show (0 : ℚ) ≤ (q : ℚ)^n.choose 2 * (1/2 : ℚ)^deficit w by positivity)
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ.filter fun w : Perm (Fin n) => h ≤ deficit w)
    (fun w hw => hpoint w ((Finset.mem_filter.mp hw).2))
  have hnonneg (w : Perm (Fin n)) :
      (0 : ℚ) ≤ ((q : ℚ)^n.choose 2 * (2/(q : ℚ))^h) * (1/2 : ℚ)^deficit w := by positivity
  have hall := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun w : Perm (Fin n) => h ≤ deficit w) Finset.univ)
    (fun w _ _ => hnonneg w)
  have hweight := sum_half_deficit_le n
  have hscale := mul_le_mul_of_nonneg_left hweight
    (show (0 : ℚ) ≤ (q : ℚ)^n.choose 2 * (2/(q : ℚ))^h by positivity)
  rw [Finset.mul_sum] at hscale
  calc
    _ ≤ ∑ w ∈ Finset.univ.filter (fun w : Perm (Fin n) => h ≤ deficit w),
        ((q : ℚ)^n.choose 2 * (2/(q : ℚ))^h) * (1/2 : ℚ)^deficit w := hsum
    _ ≤ ∑ w : Perm (Fin n),
        ((q : ℚ)^n.choose 2 * (2/(q : ℚ))^h) * (1/2 : ℚ)^deficit w := hall
    _ ≤ ((q : ℚ)^n.choose 2 * (2/(q : ℚ))^h) * 2^n := hscale
    _ = _ := by ring

/-- Count an actual set of full flags by covering it with the indicated
unitriangular cells. The cell sizes themselves were proved in `SchubertCells`. -/
theorem card_flags_le_cell_sum (K : Type*) [Field K] [Fintype K]
    (n h : ℕ) (P : Set (CompleteFlag K (Fin n → K) n))
    (hP : ∀ F ∈ P, ∃ w : Perm (Fin n),
      h ≤ deficit w ∧ F.space ∈ cellFamily K n w) :
    Nat.card P ≤ ∑ w ∈ Finset.univ.filter (fun w : Perm (Fin n) => h ≤ deficit w),
      Fintype.card K ^ inversions w := by
  let _ := Fintype.ofFinite P
  let I := {w : Perm (Fin n) // h ≤ deficit w}
  let T := (w : I) × cellFamily K n w.val
  have hw : ∀ F : P, ∃ w : I, F.val.space ∈ cellFamily K n w.val := by
    intro F
    obtain ⟨w,hd,hc⟩ := hP F.val F.property
    exact ⟨⟨w,hd⟩,hc⟩
  let f : P → T := fun F =>
    ⟨Classical.choose (hw F), ⟨F.val.space, Classical.choose_spec (hw F)⟩⟩
  have hinj : Function.Injective f := by
    intro F G hfg
    have he := congrArg (fun t : T => t.2.val) hfg
    apply Subtype.ext
    apply CompleteFlag.ext
    intro r
    exact congrFun he r
  have hc := Fintype.card_le_of_injective f hinj
  rw [Nat.card_eq_fintype_card]
  calc
    Fintype.card P ≤ Fintype.card T := hc
    _ = ∑ w : I, Fintype.card K ^ inversions w.val := by
      simp only [T, Fintype.card_sigma, card_cellFamily]
    _ = _ := by
      have hu : (Finset.univ : Finset (Perm (Fin n))).subtype
          (fun w => h ≤ deficit w) = Finset.univ := by ext w; simp
      simpa only [hu] using
        (Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
          (p := fun w : Perm (Fin n) => h ≤ deficit w)
          (fun w => Fintype.card K ^ inversions w))

/-- The final full-flag tail estimate applies to actual sets of flags. -/
theorem card_flags_tail_bound (K : Type*) [Field K] [Fintype K]
    (n h : ℕ) (P : Set (CompleteFlag K (Fin n → K) n))
    (hP : ∀ F ∈ P, ∃ w : Perm (Fin n),
      h ≤ deficit w ∧ F.space ∈ cellFamily K n w) :
    (Nat.card P : ℚ) ≤
      2^n * (Fintype.card K : ℚ)^n.choose 2 * (2/(Fintype.card K : ℚ))^h := by
  have hc := card_flags_le_cell_sum K n h P hP
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have htail := cell_tail_bound (n := n) (h := h) hq
  have hc' : (Nat.card P : ℚ) ≤
      ∑ w ∈ Finset.univ.filter (fun w : Perm (Fin n) => h ≤ deficit w),
        (Fintype.card K : ℚ)^inversions w := by exact_mod_cast hc
  exact hc'.trans htail

theorem standard_in_cell_one (K : Type*) [Field K] (n : ℕ) :
    (SchubertCover.standardFlag K n).space ∈ cellFamily K n (1 : Perm (Fin n)) := by
  change _ ∈ MulAction.orbit (WitnessCount.upperGroup K n)
    (WitnessCount.coordinateFamily K n (permutationSets n (1 : Perm (Fin n))))
  apply MulAction.mem_orbit_iff.mpr
  refine ⟨1, ?_⟩
  rw [one_smul]
  funext r
  apply Submodule.ext
  intro v
  rw [SchubertCover.mem_standardFlag_iff]
  change (∀ j, j ∉ permutationSets n (1 : Perm (Fin n)) r → v j = 0) ↔ _
  change (∀ j : Fin n, ¬j.val < r.val → v j = 0) ↔ _
  simp only [not_lt]

@[simp] theorem inversions_one (n : ℕ) : inversions (1 : Perm (Fin n)) = 0 := by
  rw [inversions_eq_pairInversions]
  have h (i j : Fin n) : ¬ (i < j ∧ j < i) := fun h => lt_asymm h.1 h.2
  simp [pairInversions, h]

/-- All full flags reachable by `m` single-rank changes satisfy the cell tail
bound. The initial flag is arbitrary, using the proved coordinate transport. -/
theorem card_gallery_bound (K : Type*) [Field K] [Fintype K] (n m : ℕ)
    (F : CompleteFlag K (Fin n → K) n) :
    (Nat.card {H : CompleteFlag K (Fin n → K) n // Gallery F H m} : ℚ) ≤
      2^n * (Fintype.card K : ℚ)^n.choose 2 *
        (2/(Fintype.card K : ℚ))^(n.choose 2-m) := by
  rw [card_gallery_eq_standard K n F m]
  apply card_flags_tail_bound K n (n.choose 2-m)
    {H | Gallery (SchubertCover.standardFlag K n) H m}
  intro H hH
  obtain ⟨w,hw⟩ := exists_cellFamily K n H
  refine ⟨w, ?_, hw⟩
  have hi := inversions_le_of_gallery K n hH
    (standard_in_cell_one K n) hw
  rw [inversions_one, zero_add] at hi
  have hdef := inversions_add_deficit_eq_choose n w
  omega

theorem choose_two_odd (k : ℕ) : (2*k+1).choose 2 = 2*k^2+k := by
  rw [Nat.choose_two_right]
  have he : (2*k+1)*(2*k+1-1) = 2*(2*k^2+k) := by
    simp only [Nat.add_sub_cancel]
    ring
  rw [he]
  omega

theorem short_gallery_deficit (k l : ℕ) (hl : l ≤ 2*k) :
    (2*k+1).choose 2-k*(l+1) = k*(2*k-l) := by
  rw [choose_two_odd]
  have hp : k*(2*k-l)+k*l = 2*k^2 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hl]
    ring
  have hm : k*(l+1)=k*l+k := by ring
  omega

def endpointCompletions (K : Type*) [Field K] [Finite K] (k : ℕ)
    (x : IncidenceVertex K k) (l : ℕ) : Set (FullFlag K k) :=
  {F | fullEven K k F ∈ exactEvenEndpoints K k x l}

/-- Every full completion of an exact-length endpoint belongs to one gallery
ball. This is a statement about the actual incidence graph. -/
theorem card_endpointCompletions_bound (K : Type*) [Field K] [Fintype K]
    (k l : ℕ) (x : IncidenceVertex K k) (hl : l ≤ 2*k) :
    (Nat.card (endpointCompletions K k x l) : ℚ) ≤
      2^(2*k+1) * (Fintype.card K : ℚ)^(2*k^2+k) *
        (2/(Fintype.card K : ℚ))^(k*(2*k-l)) := by
  obtain ⟨y,hxy⟩ := incidence_neighbor K k x
  obtain ⟨F,hF,_⟩ := incidence_edge_completion K k hxy
  let P := endpointCompletions K k x l
  have hgal : ∀ H ∈ P, Gallery F H (k*(l+1)) := by
    intro H hH
    obtain ⟨w,hw⟩ := (mem_exactEvenEndpoints K k x l (fullEven K k H)).1 hH
    have hg := incidence_walk_gallery K k w hF (show Extends K k H (.inl (fullEven K k H)) from rfl)
    simpa only [hw] using hg
  let f : P → {H : FullFlag K k // Gallery F H (k*(l+1))} :=
    fun H => ⟨H.val,hgal H.val H.property⟩
  have hinj : Function.Injective f := by
    intro H I h
    apply Subtype.ext
    exact congrArg (fun J : {H : FullFlag K k // Gallery F H (k*(l+1))} => J.val) h
  have hc : Nat.card P ≤ Nat.card {H : FullFlag K k // Gallery F H (k*(l+1))} :=
    Nat.card_le_card_of_injective f hinj
  have hb := card_gallery_bound K (2*k+1) (k*(l+1)) F
  rw [short_gallery_deficit k l hl, choose_two_odd] at hb
  have hc' : (Nat.card P : ℚ) ≤
      (Nat.card {H : FullFlag K k // Gallery F H (k*(l+1))} : ℚ) := by exact_mod_cast hc
  exact hc'.trans hb

/-- The actual endpoint bound for an arbitrary incidence starting vertex.
Every endpoint is even, so its `(q+1)^k` full completions are disjoint from the
completions of every other endpoint. Dividing by `q^k` gives the stated bound. -/
theorem card_exactEvenEndpoints_bound (K : Type*) [Field K] [Finite K]
    (k l : ℕ) (x : IncidenceVertex K k) (hl : l ≤ 2*k) :
    ((exactEvenEndpoints K k x l).card : ℚ) ≤
      2^(2*k+1) * (Nat.card K : ℚ)^(2*k^2) *
        (2/(Nat.card K : ℚ))^(k*(2*k-l)) := by
  let _ : Fintype K := Fintype.ofFinite K
  let E := exactEvenEndpoints K k x l
  have hE : Nat.card (E : Set (EvenFlag K k)) = E.card := by
    change Nat.card ↥E = E.card
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hc : Nat.card (endpointCompletions K k x l) =
      E.card * (Fintype.card K+1)^k := by
    have hh := natCard_evenCompletions_of_set K k (E : Set (EvenFlag K k))
    rw [hE, (Nat.card_eq_fintype_card (α := K))] at hh
    exact hh
  have hb := card_endpointCompletions_bound K k l x hl
  rw [hc] at hb
  push_cast at hb
  have hq : (0 : ℚ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hpow : (Fintype.card K : ℚ)^k ≤ ((Fintype.card K : ℚ)+1)^k := by
    gcongr
    linarith
  have hmul := (mul_le_mul_of_nonneg_left hpow
    (show (0 : ℚ) ≤ E.card by positivity)).trans hb
  have hmul' : (E.card : ℚ) * (Fintype.card K : ℚ)^k ≤
      (2^(2*k+1) * (Fintype.card K : ℚ)^(2*k^2) *
        (2/(Fintype.card K : ℚ))^(k*(2*k-l))) * (Fintype.card K : ℚ)^k := by
    calc
      _ ≤ 2^(2*k+1) * (Fintype.card K : ℚ)^(2*k^2+k) *
          (2/(Fintype.card K : ℚ))^(k*(2*k-l)) := hmul
      _ = _ := by rw [pow_add]; ring
  have hfinal := le_of_mul_le_mul_right hmul' (pow_pos hq k)
  simpa only [Nat.card_eq_fintype_card, E] using hfinal

#print axioms cell_tail_bound
#print axioms card_flags_tail_bound
#print axioms card_gallery_bound
#print axioms card_endpointCompletions_bound
#print axioms card_exactEvenEndpoints_bound
end UnboundedSSE.Geometry.EndpointCount
