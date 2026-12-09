import Geometry.Routing
import Geometry.WalkPadding
import Geometry.GraphOrder

/-!
# Strict equilibrium from geometric witness counts

This theorem assembles the actual folded-graph routing, private-destination
lemma, finite-set exclusions, and layer savings estimate. Its remaining inputs
are the geometric witness and endpoint cardinalities, rather than aggregate
distance-cost inequalities.
-/

noncomputable section
namespace UnboundedSSE.Geometry

variable (K : Type*) [Field K] [Finite K] (k : ℕ)
local instance equilibriumFlagFintype : Fintype (EvenFlag K k) := Fintype.ofFinite _
local instance equilibriumPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

theorem strict_foldedGraph_of_witness_counts {q : ℕ} (hq : 64 ≤ q) (hk : 2 ≤ k)
    (W : EvenFlag K k → EvenFlag K k → Finset (EvenFlag K k))
    (hpos : ∀ u a, (foldedGraph K k).Adj u a → (W u a).Nonempty)
    (hprivate : ∀ u a, (foldedGraph K k).Adj u a →
      ∀ X ∈ W u a, X ∉ shortOddReach K k (starEven K k u) →
        PrivateDestination (foldedGraph K k) u a X (2 * k))
    (hsep : ∀ u a, (foldedGraph K k).Adj u a →
      ∀ z : OddFlag K k, z ≠ starEven K k a →
        (((W u a) ∩ shortOddReach K k z).card : ℚ) ≤
          Quantitative.separationFraction q * (W u a).card)
    (heven : ∀ u a, (foldedGraph K k).Adj u a →
      ∀ b : EvenFlag K k, ((shortEvenReach K k b).card : ℚ) ≤
        Quantitative.endpointFactor q k * (W u a).card)
    (hsphere : ∀ u a, (foldedGraph K k).Adj u a →
      ∀ b : EvenFlag K k, ∀ l < 2 * k - 1,
        ((Finset.univ.filter (fun X => (foldedGraph K k).dist b X = l)).card : ℚ) ≤
          Quantitative.endpointFactor q k * (W u a).card *
            Quantitative.tailRatio q k ^ (2 * k - 2 - l)) :
    IsStrictSSE (foldedGraph K k) := by
  refine ⟨foldedGraph_connected K k, ?_⟩
  intro u a b hlegal
  let A := W u a ∩ shortOddReach K k (starEven K k u)
  let B := W u a ∩ shortOddReach K k (starEven K k b)
  let E := shortEvenReach K k b
  have hua : starEven K k u ≠ starEven K k a := by
    intro h
    have hh := congrArg (starOdd K k) h
    simp only [starOdd_starEven] at hh
    exact hlegal.1.ne hh
  have hba : starEven K k b ≠ starEven K k a := by
    intro h
    have hh := congrArg (starOdd K k) h
    simp only [starOdd_starEven] at hh
    subst b
    exact hlegal.2.2.1 hlegal.1
  have hloss := loss_bound_of_witness_exclusions
    ((foldedGraph K k).dist u) ((swapGraph (foldedGraph K k) u a b).dist u)
    (W u a) A B E (q := q) (k := k)
    (by
      intro X hX hA hB hE
      have ho : X ∉ shortOddReach K k (starEven K k u) := by
        intro h
        exact hA (Finset.mem_inter.mpr ⟨hX, h⟩)
      have hb : X ∉ shortOddReach K k (starEven K k b) := by
        intro h
        exact hB (Finset.mem_inter.mpr ⟨hX, h⟩)
      exact private_increases_outside_reach_union K k (by omega) hlegal
        (hprivate u a hlegal.1 X hX ho) hb hE)
    (hsep u a hlegal.1 _ hua) (hsep u a hlegal.1 _ hba) (heven u a hlegal.1 b)
  have hsavings := savings_bound_of_geometric_spheres hlegal hq hk
    (foldedGraph_dist_le K k u) (by positivity : (0 : ℚ) ≤ (W u a).card)
    (hsphere u a hlegal.1 b)
  have hQ : (0 : ℚ) < (W u a).card := by
    exact_mod_cast Finset.card_pos.mpr (hpos u a hlegal.1)
  exact cost_lt_of_geometric_bounds hq hk hQ hloss hsavings

/-- A single exact-incidence endpoint estimate supplies both the even-recovery
bound and every folded-distance sphere bound needed by the swap proof. -/
theorem strict_foldedGraph_of_uniform_witness_counts {q Q : ℕ}
    (hq : 64 ≤ q) (hk : 2 ≤ k) (hQ : 0 < Q)
    (W : EvenFlag K k → EvenFlag K k → Finset (EvenFlag K k))
    (hcard : ∀ u a, (foldedGraph K k).Adj u a → (W u a).card = Q)
    (hprivate : ∀ u a, (foldedGraph K k).Adj u a →
      ∀ X ∈ W u a, X ∉ shortOddReach K k (starEven K k u) →
        PrivateDestination (foldedGraph K k) u a X (2 * k))
    (hsep : ∀ u a, (foldedGraph K k).Adj u a →
      ∀ z : OddFlag K k, z ≠ starEven K k a →
        (((W u a) ∩ shortOddReach K k z).card : ℚ) ≤
          Quantitative.separationFraction q * Q)
    (hexact : ∀ x : IncidenceVertex K k, ∀ l < 2 * k - 1,
      ((exactEvenEndpoints K k x l).card : ℚ) ≤
        Quantitative.endpointFactor q k * Q *
          Quantitative.tailRatio q k ^ (2 * k - 2 - l)) :
    IsStrictSSE (foldedGraph K k) := by
  apply strict_foldedGraph_of_witness_counts K k hq hk W
  · intro u a ha
    apply Finset.card_pos.mp
    simpa [hcard u a ha] using hQ
  · exact hprivate
  · intro u a ha z hz
    simpa [hcard u a ha] using hsep u a ha z hz
  · intro u a ha b
    have hc := Finset.card_le_card (shortEvenReach_subset_exact K k b (by omega))
    have hc' : ((shortEvenReach K k b).card : ℚ) ≤
        (exactEvenEndpoints K k (.inl b) (2 * k - 2)).card := by exact_mod_cast hc
    have he := hexact (.inl b) (2 * k - 2) (by omega)
    simp only [Nat.sub_self, pow_zero, mul_one] at he
    simpa [hcard u a ha] using hc'.trans he
  · intro u a ha b l hl
    obtain ⟨x, hx⟩ := folded_sphere_subset_exact K k b l
    have hc := Finset.card_le_card hx
    have hc' : ((Finset.univ.filter (fun X => (foldedGraph K k).dist b X = l)).card : ℚ) ≤
        (exactEvenEndpoints K k x l).card := by exact_mod_cast hc
    simpa [hcard u a ha] using hc'.trans (hexact x l hl)

theorem foldedGraph_has_edge (hk : 1 ≤ k) :
    ∃ u a : EvenFlag K k, (foldedGraph K k).Adj u a := by
  have hq := field_card_ge_two K
  have hpow : Nat.card K ≤ (Nat.card K) ^ (k ^ 2) := by
    calc
      Nat.card K = (Nat.card K)^1 := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hsize := (natCard_evenFlag_bounds K k hk).1
  have hcard : 1 < Fintype.card (EvenFlag K k) := by
    have hh : 1 < Nat.card (EvenFlag K k) := by omega
    simpa only [Nat.card_eq_fintype_card] using hh
  let : Nontrivial (EvenFlag K k) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨u⟩ := (show Nonempty (EvenFlag K k) by infer_instance)
  obtain ⟨a, ha⟩ := (foldedGraph_connected K k).preconnected.exists_adj_of_nontrivial u
  exact ⟨u, a, ha⟩

/-- The same actual private witnesses and separation bound also force the
diameter to attain the already proved routing upper bound. -/
theorem diameter_eq_of_private_witness_counts {q Q : ℕ}
    (hq : 64 ≤ q) (hk : 2 ≤ k) (hQ : 0 < Q)
    (W : EvenFlag K k → EvenFlag K k → Finset (EvenFlag K k))
    (hcard : ∀ u a, (foldedGraph K k).Adj u a → (W u a).card = Q)
    (hprivate : ∀ u a, (foldedGraph K k).Adj u a →
      ∀ X ∈ W u a, X ∉ shortOddReach K k (starEven K k u) →
        PrivateDestination (foldedGraph K k) u a X (2 * k))
    (hsep : ∀ u a, (foldedGraph K k).Adj u a →
      ∀ z : OddFlag K k, z ≠ starEven K k a →
        (((W u a) ∩ shortOddReach K k z).card : ℚ) ≤
          Quantitative.separationFraction q * Q) :
    (foldedGraph K k).diam = 2 * k := by
  obtain ⟨u, a, ha⟩ := foldedGraph_has_edge K k (by omega)
  have hneq : starEven K k u ≠ starEven K k a := by
    intro h
    have hh := congrArg (starOdd K k) h
    simp only [starOdd_starEven] at hh
    exact ha.ne hh
  have hη : Quantitative.separationFraction q < 1 := by
    have hh := Quantitative.separation_le hq
    norm_num at hh ⊢
    linarith
  have hremain : ∃ X ∈ W u a, X ∉ shortOddReach K k (starEven K k u) := by
    by_contra h
    push Not at h
    have hsub : W u a ⊆ shortOddReach K k (starEven K k u) := h
    have hs := hsep u a ha _ hneq
    rw [Finset.inter_eq_left.mpr hsub, hcard u a ha] at hs
    have hQ' : (0 : ℚ) < Q := by exact_mod_cast hQ
    nlinarith
  obtain ⟨X, hX, ho⟩ := hremain
  have hp := hprivate u a ha X hX ho
  apply le_antisymm (foldedGraph_diam_le K k)
  rw [← hp.1]
  exact SimpleGraph.dist_le_diam
    (ne_top_of_le_ne_top (ENat.natCast_ne_top (2 * k)) (foldedGraph_ediam_le K k))

end UnboundedSSE.Geometry

#print axioms UnboundedSSE.Geometry.strict_foldedGraph_of_witness_counts
