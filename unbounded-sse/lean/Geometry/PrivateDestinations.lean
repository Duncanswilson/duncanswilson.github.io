import Geometry.Witnesses
import PrivateWitness

/-!
# Private destinations from the actual flag geometry

Short odd reachability means an incidence walk from an odd flag to an even
flag with length at most `2*k-1`. Unique reachability through one odd neighbor,
together with exclusion of the actor's polar flag, implies that all short
folded routes start with the prescribed edge.

The generic result is applied to the explicit basis witness using the proved
subspace-intersection and odd-neighbor uniqueness lemmas. Connectedness and the
upper distance bound are separate routing inputs.
-/

noncomputable section
namespace UnboundedSSE.Geometry

open Module

variable (K : Type*) [Field K] (k : ℕ)

/-- The set `S(Q)` in the note, expressed using actual incidence walks. -/
def ShortOddReach (Q : OddFlag K k) (P : EvenFlag K k) : Prop :=
  ∃ p : (incidenceGraph K k).Walk (.inr Q) (.inl P), p.length ≤ 2 * k - 1

/-- The prescribed odd neighbor is the only neighbor of the actor with a short
incidence route to the destination. -/
def UniqueShortCenter (u : EvenFlag K k) (v : OddFlag K k) (X : EvenFlag K k) : Prop :=
  ∀ Q : OddFlag K k, Compatible K k u Q → ShortOddReach K k Q X → Q = v

theorem ShortOddReach.intersection {Q : OddFlag K k} {P : EvenFlag K k}
    (h : ShortOddReach K k Q P) (i : Fin k) :
    Q.subspace i ⊓ P.subspace i.rev ≠ ⊥ := by
  obtain ⟨p, hp⟩ := h
  exact short_odd_even_walk_intersection K k p hp i

theorem witness_unique_short_center (b : Basis (Fin (2*k+1)) K (Ambient K k)) :
    UniqueShortCenter K k (basisEven K k b) (basisOdd K k b) (witnessFlag K k b) := by
  intro Q hQ hreach
  obtain ⟨p, hp⟩ := hreach
  exact odd_neighbor_unique_of_short_walk K k b Q hQ p hp

/-- Even folded walks lift from the even side to the even side. -/
theorem folded_even_walk_lift {P Q : EvenFlag K k}
    (p : (foldedGraph K k).Walk P Q) (hp : p.length % 2 = 0) :
    ∃ w : (incidenceGraph K k).Walk (.inl P) (.inl Q), w.length = p.length := by
  have hl : p.length = 2 * (p.length / 2) := by omega
  have ht : toggle p.length false = false := by rw [hl, toggle_even]
  have h := folded_walk_lifts K k p false
  rw [ht] at h
  simpa [liftVertex] using h

/-- Odd folded walks lift from the odd polar start to the even endpoint. -/
theorem folded_odd_walk_lift {P Q : EvenFlag K k}
    (p : (foldedGraph K k).Walk P Q) (hp : p.length % 2 = 1) :
    ∃ w : (incidenceGraph K k).Walk (.inr (starEven K k P)) (.inl Q),
      w.length = p.length := by
  have hl : p.length = 2 * (p.length / 2) + 1 := by omega
  have ht : toggle p.length true = false := by rw [hl, toggle_odd]; rfl
  have h := folded_walk_lifts K k p true
  rw [ht] at h
  simpa [liftVertex] using h

theorem shortOddReach_of_folded_odd_walk {P Q : EvenFlag K k}
    (p : (foldedGraph K k).Walk P Q) (hp : p.length % 2 = 1)
    (hl : p.length ≤ 2 * k - 1) : ShortOddReach K k (starEven K k P) Q := by
  obtain ⟨w, hw⟩ := folded_odd_walk_lift K k p hp
  exact ⟨w, by omega⟩

/-- Any shorter even incidence route would permit another odd neighbor to reach
the witness, contradicting the proved uniqueness property. -/
theorem no_short_even_incidence_walk (hk : 0 < k)
    {u X : EvenFlag K k} {v : OddFlag K k}
    (hunique : UniqueShortCenter K k u v X)
    (halt : ∃ Q : OddFlag K k, Compatible K k u Q ∧ Q ≠ v)
    (p : (incidenceGraph K k).Walk (.inl u) (.inl X)) :
    ¬ p.length ≤ 2 * k - 2 := by
  intro hp
  obtain ⟨Q, hQ, hne⟩ := halt
  have hreach : ShortOddReach K k Q X := by
    have hadj : (incidenceGraph K k).Adj (.inr Q) (.inl u) := hQ
    refine ⟨p.cons hadj, ?_⟩
    simp only [SimpleGraph.Walk.length_cons]
    omega
  exact hne (hunique Q hQ hreach)

/-- Every folded walk to such a witness has length at least `2*k`. -/
theorem folded_walk_length_ge_of_unique_center (hk : 0 < k)
    {u X : EvenFlag K k} {v : OddFlag K k}
    (hunique : UniqueShortCenter K k u v X)
    (halt : ∃ Q : OddFlag K k, Compatible K k u Q ∧ Q ≠ v)
    (hexcluded : ¬ ShortOddReach K k (starEven K k u) X)
    (p : (foldedGraph K k).Walk u X) : 2 * k ≤ p.length := by
  by_contra hbad
  by_cases heven : p.length % 2 = 0
  · obtain ⟨w, hw⟩ := folded_even_walk_lift K k p heven
    exact no_short_even_incidence_walk K k hk hunique halt w (by omega)
  · have hodd : p.length % 2 = 1 := by omega
    exact hexcluded (shortOddReach_of_folded_odd_walk K k p hodd (by omega))

theorem folded_dist_ge_of_unique_center (hk : 0 < k)
    (hconn : (foldedGraph K k).Connected)
    {u X : EvenFlag K k} {v : OddFlag K k}
    (hunique : UniqueShortCenter K k u v X)
    (halt : ∃ Q : OddFlag K k, Compatible K k u Q ∧ Q ≠ v)
    (hexcluded : ¬ ShortOddReach K k (starEven K k u) X) :
    2 * k ≤ (foldedGraph K k).dist u X := by
  obtain ⟨p, _, hp⟩ := hconn.exists_path_of_dist u X
  have h := folded_walk_length_ge_of_unique_center K k hk hunique halt hexcluded p
  omega

/-- An alternative first neighbor is itself at distance at least `2*k` from
the destination. Odd suffixes contradict center uniqueness; even suffixes
would produce a short odd route from the actor. -/
theorem alternative_neighbor_dist_ge (hk : 0 < k)
    (hconn : (foldedGraph K k).Connected)
    {u a X : EvenFlag K k}
    (hunique : UniqueShortCenter K k u (starEven K k a) X)
    (hexcluded : ¬ ShortOddReach K k (starEven K k u) X)
    {c : EvenFlag K k} (hc : (foldedGraph K k).Adj u c) (hca : c ≠ a) :
    2 * k ≤ (foldedGraph K k).dist c X := by
  obtain ⟨p, _, hp⟩ := hconn.exists_path_of_dist c X
  by_contra hbad
  by_cases heven : p.length % 2 = 0
  · have hodd : (p.cons hc).length % 2 = 1 := by
      simp only [SimpleGraph.Walk.length_cons]
      omega
    have hlen : (p.cons hc).length ≤ 2 * k - 1 := by
      simp only [SimpleGraph.Walk.length_cons]
      omega
    exact hexcluded (shortOddReach_of_folded_odd_walk K k (p.cons hc) hodd hlen)
  · have hodd : p.length % 2 = 1 := by omega
    have hreach := shortOddReach_of_folded_odd_walk K k p hodd (by omega)
    have heq := hunique (starEven K k c) hc.2 hreach
    apply hca
    have h := congrArg (starOdd K k) heq
    simpa using h

/-- The geometric uniqueness property supplies the exact private-destination
condition used by the general swap-loss argument. -/
theorem privateDestination_of_unique_center (hk : 0 < k)
    (hconn : (foldedGraph K k).Connected)
    {u a X : EvenFlag K k}
    (hupper : (foldedGraph K k).dist u X ≤ 2 * k)
    (hunique : UniqueShortCenter K k u (starEven K k a) X)
    (halt : ∃ Q : OddFlag K k, Compatible K k u Q ∧ Q ≠ starEven K k a)
    (hexcluded : ¬ ShortOddReach K k (starEven K k u) X) :
    UnboundedSSE.PrivateDestination (foldedGraph K k) u a X (2 * k) := by
  constructor
  · exact le_antisymm hupper
      (folded_dist_ge_of_unique_center K k hk hconn hunique halt hexcluded)
  · intro c hc hca
    exact alternative_neighbor_dist_ge K k hk hconn hunique hexcluded hc hca

/-- Application to the explicit basis witness. The alternate neighbor is
constructed explicitly; only routing and exclusion of the actor's polar center
remain as inputs. -/
theorem basis_witness_privateDestination (hk : 0 < k)
    (hconn : (foldedGraph K k).Connected)
    (b : Basis (Fin (2*k+1)) K (Ambient K k)) (a : EvenFlag K k)
    (ha : starEven K k a = basisOdd K k b)
    (hupper : (foldedGraph K k).dist (basisEven K k b) (witnessFlag K k b) ≤ 2 * k)
    (hexcluded : ¬ ShortOddReach K k (starEven K k (basisEven K k b))
      (witnessFlag K k b)) :
    UnboundedSSE.PrivateDestination (foldedGraph K k) (basisEven K k b) a
      (witnessFlag K k b) (2 * k) := by
  apply privateDestination_of_unique_center K k hk hconn hupper
  · simpa only [ha] using witness_unique_short_center K k b
  · simpa only [ha] using exists_other_odd_neighbor K k b (by omega)
  · exact hexcluded

end UnboundedSSE.Geometry

#print axioms UnboundedSSE.Geometry.basis_witness_privateDestination
