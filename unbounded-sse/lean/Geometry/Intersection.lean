import Geometry.Walks

/-!
# A necessary intersection condition for short incidence walks

We extend each partial flag to a monotone family indexed by all natural ranks.
Across an incidence edge, increasing the requested rank by one contains the
previous subspace. Splitting a walk at a suitable position therefore produces
a nonzero subspace contained in both prescribed endpoint subspaces.

This proves the actual geometric intersection condition; no endpoint count or
separation estimate is assumed.
-/

noncomputable section
namespace UnboundedSSE.Geometry

open Module

variable (K : Type*) [Field K] (k : ℕ)

/-- Extend the index sequence of a partial flag by the whole ambient space. -/
def flagLevel {ε : ℕ} (P : HalfFlag K k ε) (i : ℕ) : Submodule K (Ambient K k) :=
  if h : i < k then P.subspace ⟨i, h⟩ else ⊤

theorem flagLevel_monotone {ε : ℕ} (P : HalfFlag K k ε) :
    Monotone (flagLevel K k P) := by
  intro i j hij
  unfold flagLevel
  split_ifs with hi hj
  · exact P.monotone_subspace hij
  · exact le_top
  · omega
  · exact le_rfl

theorem compatible_flagLevel_same {P : EvenFlag K k} {Q : OddFlag K k}
    (h : Compatible K k P Q) (i : ℕ) :
    flagLevel K k Q i ≤ flagLevel K k P i := by
  unfold flagLevel
  split_ifs with hi
  · exact h.1 ⟨i, hi⟩
  · exact le_rfl

theorem compatible_flagLevel_lt {P : EvenFlag K k} {Q : OddFlag K k}
    (h : Compatible K k P Q) {i j : ℕ} (hij : i < j) :
    flagLevel K k P i ≤ flagLevel K k Q j := by
  unfold flagLevel
  split_ifs with hi hj
  · exact h.2 ⟨i, hi⟩ ⟨j, hj⟩ hij
  · exact le_top
  · omega
  · exact le_rfl

/-- Request rank `r`, rounding up to a rank in the relevant partial flag.
Rank zero is the zero space. Beyond the available flag, this is the whole space. -/
def rankSpace (x : IncidenceVertex K k) (r : ℕ) : Submodule K (Ambient K k) :=
  if r = 0 then ⊥ else
    match x with
    | .inl P => flagLevel K k P ((r - 1) / 2)
    | .inr Q => flagLevel K k Q (r / 2)

theorem rankSpace_monotone (x : IncidenceVertex K k) :
    Monotone (rankSpace K k x) := by
  intro a b hab
  by_cases ha : a = 0
  · simp [rankSpace, ha]
  have hb : b ≠ 0 := by omega
  cases x with
  | inl P =>
    simp only [rankSpace, ha, hb, if_false]
    apply flagLevel_monotone K k P
    omega
  | inr Q =>
    simp only [rankSpace, ha, hb, if_false]
    apply flagLevel_monotone K k Q
    omega

@[simp]
theorem rankSpace_even (P : EvenFlag K k) (i : Fin k) :
    rankSpace K k (.inl P) (2 * i.val + 2) = P.subspace i := by
  have hn : 2 * i.val + 2 ≠ 0 := by omega
  have hd : (2 * i.val + 2 - 1) / 2 = i.val := by omega
  simp only [rankSpace, if_neg hn]
  rw [hd]
  simp [flagLevel, i.isLt]

@[simp]
theorem rankSpace_odd (Q : OddFlag K k) (i : Fin k) :
    rankSpace K k (.inr Q) (2 * i.val + 1) = Q.subspace i := by
  have hn : 2 * i.val + 1 ≠ 0 := by omega
  have hd : (2 * i.val + 1) / 2 = i.val := by omega
  simp only [rankSpace, if_neg hn]
  rw [hd]
  simp [flagLevel, i.isLt]

/-- Increasing rank by one transports a subspace across an incidence edge. -/
theorem rankSpace_step {x y : IncidenceVertex K k}
    (h : (incidenceGraph K k).Adj x y) (r : ℕ) :
    rankSpace K k x r ≤ rankSpace K k y (r + 1) := by
  by_cases hr : r = 0
  · simp [rankSpace, hr]
  have hr' : r + 1 ≠ 0 := by omega
  cases x with
  | inl P =>
    cases y with
    | inl R => exact False.elim h
    | inr Q =>
      simp only [rankSpace, hr, hr', if_false]
      apply compatible_flagLevel_lt K k h
      omega
  | inr Q =>
    cases y with
    | inr R => exact False.elim h
    | inl P =>
      simp only [rankSpace, hr, hr', if_false, Nat.add_sub_cancel]
      exact compatible_flagLevel_same K k h (r / 2)

/-- Transport a subspace along an entire incidence walk. -/
theorem rankSpace_walk {x y : IncidenceVertex K k}
    (p : (incidenceGraph K k).Walk x y) (r : ℕ) :
    rankSpace K k x r ≤ rankSpace K k y (r + p.length) := by
  induction p generalizing r with
  | nil => simp
  | @cons x z y h p ih =>
    have hs := le_trans (rankSpace_step K k h r) (ih (r + 1))
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs

/-- A positive first rank always contains a nonzero subspace when the flag has
at least one level. -/
theorem rankSpace_one_ne_bot (hk : 0 < k) (x : IncidenceVertex K k) :
    rankSpace K k x 1 ≠ ⊥ := by
  let i : Fin k := ⟨0, hk⟩
  cases x with
  | inl P =>
    have he : rankSpace K k (.inl P) 1 = P.subspace i := by
      simp [rankSpace, flagLevel, hk, i]
    rw [he]
    intro hb
    have hd := P.finrank_subspace i
    rw [hb] at hd
    simp [i] at hd
  | inr Q =>
    have he : rankSpace K k (.inr Q) 1 = Q.subspace i := by
      simp [rankSpace, flagLevel, hk, i]
    rw [he]
    intro hb
    have hd := Q.finrank_subspace i
    rw [hb] at hd
    simp [i] at hd

/-- A general short-walk intersection bound, obtained by splitting the walk
where the rank descending from the first endpoint reaches one. -/
theorem rankSpace_intersection_ne_bot (hk : 0 < k)
    {x y : IncidenceVertex K k} (p : (incidenceGraph K k).Walk x y)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hl : p.length ≤ a + b - 2) :
    rankSpace K k x a ⊓ rankSpace K k y b ≠ ⊥ := by
  let z := p.getVert (a - 1)
  have hleft : rankSpace K k z 1 ≤ rankSpace K k x a := by
    have ht := rankSpace_walk K k (p.take (a - 1)).reverse 1
    apply le_trans ht
    apply rankSpace_monotone K k x
    simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.take_length]
    omega
  have hright : rankSpace K k z 1 ≤ rankSpace K k y b := by
    have ht := rankSpace_walk K k (p.drop (a - 1)) 1
    apply le_trans ht
    apply rankSpace_monotone K k y
    simp only [SimpleGraph.Walk.drop_length]
    omega
  intro heq
  have hbot : rankSpace K k z 1 ≤ ⊥ := by
    rw [← heq]
    exact le_inf hleft hright
  exact rankSpace_one_ne_bot K k hk z (le_bot_iff.mp hbot)

/-- The necessary intersection condition from the research note. For odd rank
`2*i+1`, the opposite even rank is `2*k-2*i`, indexed by `i.rev`. -/
theorem short_odd_even_walk_intersection {Q : OddFlag K k} {P : EvenFlag K k}
    (p : (incidenceGraph K k).Walk (.inr Q) (.inl P))
    (hl : p.length ≤ 2 * k - 1) (i : Fin k) :
    Q.subspace i ⊓ P.subspace i.rev ≠ ⊥ := by
  have hk : 0 < k := by have := i.isLt; omega
  have hr : 2 * k - 1 = (2 * i.val + 1) + (2 * i.rev.val + 2) - 2 := by
    simp only [Fin.val_rev]
    have := i.isLt
    omega
  have h := rankSpace_intersection_ne_bot K k hk p
    (a := 2 * i.val + 1) (b := 2 * i.rev.val + 2)
    (by omega) (by omega) (by omega)
  simpa only [rankSpace_odd, rankSpace_even] using h

end UnboundedSSE.Geometry

#print axioms UnboundedSSE.Geometry.short_odd_even_walk_intersection
