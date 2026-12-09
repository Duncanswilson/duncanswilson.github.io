import Geometry.Witnesses
import Geometry.Routing

/-!
# Reachability of the constructed witnesses

The general exact-length sorting route, combined with the proved uniqueness
of the first odd flag, supplies the witness route. No separate special-case
sorting-network argument is needed.
-/

noncomputable section
namespace UnboundedSSE.Geometry
open Module

variable (K : Type*) [Field K] (k : ℕ)

theorem witness_reachable_from_prescribed_odd
    (b : Basis (Fin (2*k+1)) K (Ambient K k)) (hk : 1 ≤ k) :
    ∃ p : (incidenceGraph K k).Walk (.inr (basisOdd K k b))
      (.inl (witnessFlag K k b)), p.length = 2*k-1 := by
  generalize hu : basisEven K k b = u
  generalize hx : witnessFlag K k b = x
  obtain ⟨p, hp⟩ := incidence_even_route K k u x
  cases p with
  | nil => simp only [SimpleGraph.Walk.length_nil] at hp; omega
  | @cons _ middle _ hfirst tail =>
    cases middle with
    | inl P => exact False.elim hfirst
    | inr Q =>
      subst u
      subst x
      have hlen : tail.length = 2*k-1 := by
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega
      have hQ := odd_neighbor_unique_of_short_walk K k b Q hfirst tail hlen.le
      subst Q
      exact ⟨tail, hlen⟩

#print axioms witness_reachable_from_prescribed_odd

end UnboundedSSE.Geometry
