import Geometry.Walks
import PrivateWitness
import FiniteLayers

/-!
# Geometry of a swap in the folded flag graph

These results apply proved walk lifting to actual swapped shortest paths.
Recovered private witnesses lie in one of two explicitly defined incidence
reachability sets. No cardinality estimate for those sets is assumed here.
-/

noncomputable section
namespace UnboundedSSE.Geometry

variable (K : Type*) [Field K] (k : ℕ)

theorem even_folded_walk_lifts {P Q : EvenFlag K k}
    (p : (foldedGraph K k).Walk P Q) {n : ℕ} (hlen : p.length = 2 * n) :
    ∃ w : (incidenceGraph K k).Walk (.inl P) (.inl Q), w.length = p.length := by
  have h := folded_walk_lifts K k p false
  have ht : toggle p.length false = false := by rw [hlen, toggle_even]
  rw [ht] at h
  simpa [liftVertex] using h

theorem odd_folded_walk_lifts {P Q : EvenFlag K k}
    (p : (foldedGraph K k).Walk P Q) {n : ℕ} (hlen : p.length = 2 * n + 1) :
    ∃ w : (incidenceGraph K k).Walk (.inr (starEven K k P)) (.inl Q),
      w.length = p.length := by
  have h := folded_walk_lifts K k p true
  have ht : toggle p.length true = false := by rw [hlen, toggle_odd]; rfl
  rw [ht] at h
  simpa [liftVertex] using h

variable [Finite K]
local instance swapGeometryFlagFintype : Fintype (EvenFlag K k) := Fintype.ofFinite _
local instance swapGeometryPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- The odd-center set `S(z)` from the written proof. -/
def shortOddReach (z : OddFlag K k) : Finset (EvenFlag K k) :=
  Finset.univ.filter fun X => ∃ w : (incidenceGraph K k).Walk (.inr z) (.inl X),
    w.length ≤ 2 * k - 1

/-- Endpoints of short even-to-even incidence walks. -/
def shortEvenReach (u : EvenFlag K k) : Finset (EvenFlag K k) :=
  Finset.univ.filter fun X => ∃ w : (incidenceGraph K k).Walk (.inl u) (.inl X),
    w.length ≤ 2 * k - 2

@[simp] theorem mem_shortOddReach (z : OddFlag K k) (X : EvenFlag K k) :
    X ∈ shortOddReach K k z ↔
      ∃ w : (incidenceGraph K k).Walk (.inr z) (.inl X), w.length ≤ 2 * k - 1 := by
  simp [shortOddReach]

@[simp] theorem mem_shortEvenReach (u X : EvenFlag K k) :
    X ∈ shortEvenReach K k u ↔
      ∃ w : (incidenceGraph K k).Walk (.inl u) (.inl X), w.length ≤ 2 * k - 2 := by
  simp [shortEvenReach]

/-- The even/odd suffix dichotomy in the damage estimate, for actual
private destinations and actual legal swaps in the folded graph. -/
theorem private_recovered_mem_reach_union {u a b X : EvenFlag K k}
    (hk : 1 ≤ k) (hlegal : IsLegalSwap (foldedGraph K k) u a b)
    (hprivate : PrivateDestination (foldedGraph K k) u a X (2 * k))
    (hrecovered : (swapGraph (foldedGraph K k) u a b).dist u X ≤ 2 * k) :
    X ∈ shortOddReach K k (starEven K k b) ∪ shortEvenReach K k b := by
  obtain ⟨p, _, _, hp⟩ := private_recovered_exists_original_suffix hlegal
    (by omega : 0 < 2 * k) hprivate hrecovered
  obtain ⟨n, hEven | hOdd⟩ := Nat.even_or_odd' p.length
  · obtain ⟨w, hw⟩ := even_folded_walk_lifts K k p hEven
    apply Finset.mem_union.mpr
    right
    exact (mem_shortEvenReach K k b X).mpr ⟨w, by omega⟩
  · obtain ⟨w, hw⟩ := odd_folded_walk_lifts K k p hOdd
    apply Finset.mem_union.mpr
    left
    exact (mem_shortOddReach K k (starEven K k b) X).mpr ⟨w, by omega⟩

theorem private_increases_outside_reach_union {u a b X : EvenFlag K k}
    (hk : 1 ≤ k) (hlegal : IsLegalSwap (foldedGraph K k) u a b)
    (hprivate : PrivateDestination (foldedGraph K k) u a X (2 * k))
    (ho : X ∉ shortOddReach K k (starEven K k b))
    (he : X ∉ shortEvenReach K k b) :
    (foldedGraph K k).dist u X < (swapGraph (foldedGraph K k) u a b).dist u X := by
  rw [hprivate.1]
  by_contra h
  have hh := private_recovered_mem_reach_union K k hk hlegal hprivate (by omega)
  simp [ho, he] at hh

end UnboundedSSE.Geometry

#print axioms UnboundedSSE.Geometry.private_recovered_mem_reach_union
