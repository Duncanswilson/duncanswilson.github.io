import Geometry.Routing
import Geometry.SwapGeometry

noncomputable section
namespace UnboundedSSE.Geometry

variable (K : Type*) [Field K] (k : ℕ)

def incidenceParity : IncidenceVertex K k → Bool
  | .inl _ => false
  | .inr _ => true

theorem incidence_adj_parity {x y : IncidenceVertex K k}
    (h : (incidenceGraph K k).Adj x y) :
    incidenceParity K k y = !(incidenceParity K k x) := by
  cases x <;> cases y <;> simp_all [incidenceGraph, incidenceParity]

theorem incidence_walk_parity {x y : IncidenceVertex K k}
    (p : (incidenceGraph K k).Walk x y) :
    incidenceParity K k y = toggle p.length (incidenceParity K k x) := by
  induction p with
  | nil => rfl
  | @cons x z y h p ih =>
    simpa only [SimpleGraph.Walk.length_cons, toggle, incidence_adj_parity K k h] using ih

theorem even_incidence_walk_length {P Q : EvenFlag K k}
    (p : (incidenceGraph K k).Walk (.inl P) (.inl Q)) : Even p.length := by
  have hp := incidence_walk_parity K k p
  obtain ⟨n, hn | hn⟩ := Nat.even_or_odd' p.length
  · exact ⟨n, by omega⟩
  · simp [hn, incidenceParity] at hp

theorem incidence_neighbor (x : IncidenceVertex K k) :
    ∃ y, (incidenceGraph K k).Adj x y := by
  cases x with
  | inl P =>
    refine ⟨.inr (fullOdd K k (completeEven K k P)), ?_⟩
    have h := compatible_full_parts K k (completeEven K k P)
    simpa [incidenceGraph] using h
  | inr Q =>
    refine ⟨.inl (starOdd K k (fullOdd K k (completeEven K k (starOdd K k Q)))), ?_⟩
    have h := compatible_full_parts K k (completeEven K k (starOdd K k Q))
    have hh := compatible_polarity K k h
    simpa [incidenceGraph] using hh

theorem walk_pad_two {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hneigh : ∃ z, G.Adj u z) (m : ℕ) :
    ∃ w : G.Walk u v, w.length = p.length + 2 * m := by
  obtain ⟨z, hz⟩ := hneigh
  induction m with
  | zero => exact ⟨p, by simp⟩
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨.cons hz (.cons hz.symm w), by simp [hw]; omega⟩

/-- Even-to-even incidence walks of bounded length can be padded to any larger
even length. Thus a short-even ball is contained in one exact-length layer. -/
theorem even_incidence_walk_pad {P Q : EvenFlag K k}
    (p : (incidenceGraph K k).Walk (.inl P) (.inl Q)) {m : ℕ}
    (hm : p.length ≤ 2 * m) :
    ∃ w : (incidenceGraph K k).Walk (.inl P) (.inl Q), w.length = 2 * m := by
  obtain ⟨n, hn⟩ := even_incidence_walk_length K k p
  have hnm : n ≤ m := by omega
  obtain ⟨w, hw⟩ := walk_pad_two p (incidence_neighbor K k _) (m - n)
  exact ⟨w, by omega⟩

variable [Finite K]
local instance walkPaddingFlagFintype : Fintype (EvenFlag K k) := Fintype.ofFinite _
local instance walkPaddingPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/-- The exact incidence endpoint set, restricted to even endpoints. -/
def exactEvenEndpoints (x : IncidenceVertex K k) (l : ℕ) : Finset (EvenFlag K k) :=
  Finset.univ.filter fun X => ∃ w : (incidenceGraph K k).Walk x (.inl X), w.length = l

@[simp] theorem mem_exactEvenEndpoints (x : IncidenceVertex K k) (l : ℕ) (X : EvenFlag K k) :
    X ∈ exactEvenEndpoints K k x l ↔
      ∃ w : (incidenceGraph K k).Walk x (.inl X), w.length = l := by
  simp [exactEvenEndpoints]

theorem shortEvenReach_subset_exact (P : EvenFlag K k) (hk : 1 ≤ k) :
    shortEvenReach K k P ⊆ exactEvenEndpoints K k (.inl P) (2 * k - 2) := by
  intro X hX
  obtain ⟨p, hp⟩ := (mem_shortEvenReach K k P X).mp hX
  obtain ⟨w, hw⟩ := even_incidence_walk_pad K k p (m := k - 1) (by omega)
  exact (mem_exactEvenEndpoints K k _ _ _).mpr ⟨w, by omega⟩

/-- A sphere in the folded graph injects into the exact incidence endpoint set
with the starting parity chosen to make the endpoint even. -/
theorem folded_sphere_subset_exact (P : EvenFlag K k) (l : ℕ) :
    ∃ x : IncidenceVertex K k,
      (Finset.univ.filter (fun X => (foldedGraph K k).dist P X = l)) ⊆
        exactEvenEndpoints K k x l := by
  obtain ⟨n, hn | hn⟩ := Nat.even_or_odd' l
  · refine ⟨.inl P, ?_⟩
    intro X hX
    have hd : (foldedGraph K k).dist P X = l := (Finset.mem_filter.mp hX).2
    obtain ⟨p, _, hp⟩ := (foldedGraph_connected K k).exists_path_of_dist P X
    obtain ⟨w, hw⟩ := even_folded_walk_lifts K k p (by omega : p.length = 2 * n)
    exact (mem_exactEvenEndpoints K k _ _ _).mpr ⟨w, by omega⟩
  · refine ⟨.inr (starEven K k P), ?_⟩
    intro X hX
    have hd : (foldedGraph K k).dist P X = l := (Finset.mem_filter.mp hX).2
    obtain ⟨p, _, hp⟩ := (foldedGraph_connected K k).exists_path_of_dist P X
    obtain ⟨w, hw⟩ := odd_folded_walk_lifts K k p (by omega : p.length = 2 * n + 1)
    exact (mem_exactEvenEndpoints K k _ _ _).mpr ⟨w, by omega⟩

end UnboundedSSE.Geometry

#print axioms UnboundedSSE.Geometry.even_incidence_walk_pad
#print axioms UnboundedSSE.Geometry.folded_sphere_subset_exact
