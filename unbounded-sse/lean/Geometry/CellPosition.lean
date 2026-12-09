import Geometry.SchubertCells
import Geometry.PermutationPrefixes
import Geometry.Gallery

/-! Relative-position cells are determined by intersection dimensions.
Changing one rank changes their inversion number by at most one. -/

noncomputable section
attribute [local instance] Classical.propDecidable
namespace UnboundedSSE.Geometry.SchubertCells
open Module DegreeDiameter Equiv WitnessCount PermutationInversions

variable (K : Type*) [Field K] (n : ℕ)

def lowerSet (s : Fin (n+1)) : Set (Fin n) := {j | j.val < s.val}

theorem upper_map_lowerSet (g : upperGroup K n) (s : Fin (n+1)) :
    (coordinateSupport K n (lowerSet n s)).map
      (upperLinearEquiv K n g).toLinearMap = coordinateSupport K n (lowerSet n s) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · change (coordinateSupport K n (lowerSet n s)).map g.val.val.mulVecLin ≤ _
    apply (map_coordinateSupport_le_iff K n _ _).mpr
    intro i j hi hj
    have hi' : ¬i.val < s.val := hi
    have hj' : j.val < s.val := hj
    have hji : j < i := by change j.val < i.val; omega
    simpa [ne_of_gt hji] using g.property i j (by omega)
  · exact (upperLinearEquiv K n g).finrank_map_eq _

theorem finrank_cell_intersection {w : Perm (Fin n)}
    {F : CompleteFlag K (Fin n → K) n} (hF : F.space ∈ cellFamily K n w)
    (r s : Fin (n+1)) :
    finrank K ↥(F r ⊓ coordinateSupport K n (lowerSet n s)) =
      Fintype.card ↥(permutationSets n w r ∩ lowerSet n s) := by
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hF
  have hFr : (coordinateSupport K n (permutationSets n w r)).map
      (upperLinearEquiv K n g).toLinearMap = F r := congrFun hg r
  have hs := upper_map_lowerSet K n g s
  rw [← hFr, ← hs]
  rw [← Submodule.map_inf _ (upperLinearEquiv K n g).injective]
  rw [(upperLinearEquiv K n g).finrank_map_eq, coordinateSupport_inf]
  simpa only [← Nat.card_eq_fintype_card] using
    finrank_coordinateSupport K n (permutationSets n w r ∩ lowerSet n s)

theorem card_lowerSet_succ (C : Set (Fin n)) (j : Fin n) :
    Fintype.card ↥(C ∩ lowerSet n j.succ) =
      Fintype.card ↥(C ∩ lowerSet n j.castSucc) + if j∈C then 1 else 0 := by
  classical
  have hp : ∀ x : Fin n,
      (if x∈C ∧ x.val<j.val+1 then (1:ℕ) else 0) =
        (if x∈C ∧ x.val<j.val then 1 else 0) +
        (if x=j ∧ j∈C then 1 else 0) := by
    intro x
    by_cases hc : x∈C
    · by_cases hx : x=j
      · subst x; simp [hc]
      · have hne : x.val ≠ j.val := fun he ↦ hx (Fin.ext he)
        by_cases hlt : x.val<j.val
        · simp [hc, hx, hlt, show x.val<j.val+1 by omega]
        · simp [hc, hx, hlt, show ¬x.val<j.val+1 from by omega]
    · by_cases hx : x=j
      · subst x; simp [hc]
      · simp [hc, hx]
  have hcard (r : Fin (n+1)) : Fintype.card ↥(C∩lowerSet n r) =
      (Finset.univ.filter (fun x : Fin n ↦ x∈C ∧ x.val<r.val)).card :=
    Fintype.card_of_subtype _ (by intro x; simp [lowerSet])
  rw [hcard, hcard, Finset.card_filter, Finset.card_filter]
  simp only [Fin.val_succ, Fin.val_castSucc]
  simp_rw [hp]
  rw [Finset.sum_add_distrib]
  congr 1
  by_cases hc : j∈C <;> simp [hc]

theorem eq_of_card_inter_lowerSet_eq (C D : Set (Fin n))
    (h : ∀ s : Fin (n+1), Fintype.card ↥(C∩lowerSet n s) =
      Fintype.card ↥(D∩lowerSet n s)) : C=D := by
  ext j
  have h0 := h j.castSucc
  have h1 := h j.succ
  rw [card_lowerSet_succ, card_lowerSet_succ] at h1
  by_cases hc : j∈C <;> by_cases hd : j∈D <;> simp_all

/-- A rank subspace determines its pivot-prefix set, independently of the
unitriangular representative chosen for the cell. -/
theorem prefix_eq_of_cell_rank_eq {w z : Perm (Fin n)}
    {F H : CompleteFlag K (Fin n → K) n}
    (hF : F.space ∈ cellFamily K n w) (hH : H.space ∈ cellFamily K n z)
    (r : Fin (n+1)) (he : F r = H r) : PrefixSet w r = PrefixSet z r := by
  rw [← permutationSets_eq_prefix, ← permutationSets_eq_prefix]
  apply eq_of_card_inter_lowerSet_eq
  intro s
  rw [← finrank_cell_intersection K n hF r s, ← finrank_cell_intersection K n hH r s, he]

theorem cell_position_unique {w z : Perm (Fin n)}
    {F : CompleteFlag K (Fin n → K) n}
    (hw : F.space ∈ cellFamily K n w) (hz : F.space ∈ cellFamily K n z) : w=z := by
  apply Equiv.ext
  intro i
  exact entry_eq_of_prefix_eq w z i
    (prefix_eq_of_cell_rank_eq K n hw hz _ rfl)
    (prefix_eq_of_cell_rank_eq K n hw hz _ rfl)

theorem inversions_le_of_singleRankChange {w z : Perm (Fin n)}
    {F H : CompleteFlag K (Fin n → K) n}
    (hF : F.space ∈ cellFamily K n w) (hH : H.space ∈ cellFamily K n z)
    (hstep : SingleRankChange F H) : inversions z ≤ inversions w + 1 := by
  obtain ⟨r, hr⟩ := hstep
  by_cases h0 : r.val=0
  · have hFH : F=H := by
      apply CompleteFlag.ext
      intro s
      by_cases hs : s=r
      · subst s
        have he : r=0 := Fin.ext h0
        subst r
        rw [F.space_zero, H.space_zero]
      · exact hr s hs
    subst H
    have hwz := cell_position_unique K n hF hH
    rw [hwz]
    omega
  by_cases hn : r.val=n
  · have hFH : F=H := by
      apply CompleteFlag.ext
      intro s
      by_cases hs : s=r
      · subst s
        have he : r=Fin.last n := Fin.ext hn
        subst r
        rw [F.space_last, H.space_last]
      · exact hr s hs
    subst H
    have hwz := cell_position_unique K n hF hH
    rw [hwz]
    omega
  let a : Fin n := ⟨r.val-1, by have := r.isLt; omega⟩
  let b : Fin n := ⟨r.val, by have := r.isLt; omega⟩
  have hab : b.val=a.val+1 := by dsimp [a,b]; omega
  have hp : ∀ s : Fin (n+1), s.val ≠ b.val → PrefixSet w s=PrefixSet z s := by
    intro s hs
    apply prefix_eq_of_cell_rank_eq K n hF hH
    apply hr
    intro he
    apply hs
    subst s
    rfl
  rcases eq_or_adjacent_swap_of_prefixes w z a b hab hp with hz | hz
  · rw [hz]
    omega
  · rw [hz]
    exact inversions_adjacent_swap_le w a b hab

/-- A gallery increases inversion number by at most its number of steps. -/
theorem inversions_le_of_gallery {F H : CompleteFlag K (Fin n → K) n} {m : ℕ}
    (hg : Gallery F H m) {w z : Perm (Fin n)}
    (hF : F.space∈cellFamily K n w) (hH : H.space∈cellFamily K n z) :
    inversions z ≤ inversions w + m := by
  induction hg generalizing z with
  | refl =>
    have he := cell_position_unique K n hF hH
    simp [he]
  | @snoc H I m hg hs ih =>
    obtain ⟨y, hy⟩ := exists_cellFamily K n H
    have hb := ih hy
    have hc := inversions_le_of_singleRankChange K n hy hH hs
    omega

end UnboundedSSE.Geometry.SchubertCells

#print axioms UnboundedSSE.Geometry.SchubertCells.prefix_eq_of_cell_rank_eq
#print axioms UnboundedSSE.Geometry.SchubertCells.inversions_le_of_gallery
