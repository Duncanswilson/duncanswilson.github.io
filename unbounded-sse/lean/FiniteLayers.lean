import SwapPaths

/-!
# Finite distance-layer accounting

Exact finite sums connect bounds on the number of short-distance destinations
to total possible savings of a graph swap.
-/

namespace UnboundedSSE
universe u
variable {V : Type u} [Fintype V]

theorem sum_truncated_sub_eq_layers (f : V → ℕ) (m : ℕ) :
    (∑ x, (m - f x)) =
      ∑ l ∈ Finset.range m,
        (Finset.univ.filter (fun x => f x = l)).card * (m - l) := by
  classical
  have hx : ∀ x : V, m - f x =
      ∑ l ∈ Finset.range m, if f x = l then m - l else 0 := by
    intro x
    by_cases h : f x < m
    · simp [Finset.sum_ite_eq, h]
    · have hm : m - f x = 0 := by omega
      simp [Finset.sum_ite_eq, h, hm]
  simp_rw [hx]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  simp [Finset.sum_ite, Finset.sum_const]

/-- Any upper bounds on original-metric sphere cardinalities bound the total
possible savings. The sphere estimates are geometric inputs; this theorem
derives the aggregate sum instead of assuming it. -/
theorem savings_le_weighted_spheres {G : SimpleGraph V} {v a b : V}
    (hlegal : IsLegalSwap G v a b) {D : ℕ} (hD : ∀ x, G.dist v x ≤ D) :
    savings (G.dist v) ((swapGraph G v a b).dist v) ≤
      ∑ l ∈ Finset.range (D - 1),
        (Finset.univ.filter (fun x => G.dist b x = l)).card * (D - 1 - l) := by
  have hs := savings_le_distance_deficit_sum hlegal hD
  have he : (∑ x, (D - (1 + G.dist b x))) = ∑ x, (D - 1 - G.dist b x) := by
    apply Finset.sum_congr rfl
    intro x _
    omega
  rw [he, sum_truncated_sub_eq_layers] at hs
  exact hs

theorem savings_le_weighted_sphere_bounds {G : SimpleGraph V} {v a b : V}
    (hlegal : IsLegalSwap G v a b) {D : ℕ} (hD : ∀ x, G.dist v x ≤ D)
    (L : ℕ → ℚ)
    (hL : ∀ l < D - 1,
      ((Finset.univ.filter (fun x => G.dist b x = l)).card : ℚ) ≤ L l) :
    (savings (G.dist v) ((swapGraph G v a b).dist v) : ℚ) ≤
      ∑ l ∈ Finset.range (D - 1), L l * (D - 1 - l) := by
  have hs := savings_le_weighted_spheres hlegal hD
  have hs' : (savings (G.dist v) ((swapGraph G v a b).dist v) : ℚ) ≤
      ∑ l ∈ Finset.range (D - 1),
        ((Finset.univ.filter (fun x => G.dist b x = l)).card : ℚ) *
          ((D - 1 - l : ℕ) : ℚ) := by
    exact_mod_cast hs
  refine hs'.trans ?_
  apply Finset.sum_le_sum
  intro l hl
  have hl' : l < D - 1 := Finset.mem_range.mp hl
  have he : ((D - 1 - l : ℕ) : ℚ) = (D - 1 - l : ℚ) := by
    have hDpos : 1 ≤ D := by omega
    rw [Nat.cast_sub (by omega : l ≤ D - 1), Nat.cast_sub hDpos]
    simp
  rw [← he]
  exact mul_le_mul_of_nonneg_right (hL l hl') (by positivity)

theorem weightedGeometric_eq_sum (r : ℚ) (m : ℕ) :
    Quantitative.weightedGeometricSum r m =
      ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℚ) * r ^ j := by
  induction m with
  | zero => simp [Quantitative.weightedGeometricSum]
  | succ m ih => simp [Quantitative.weightedGeometricSum, Finset.sum_range_succ, ih]

theorem reverse_weighted_geometric (r : ℚ) (m : ℕ) :
    (∑ l ∈ Finset.range m, ((m - l : ℕ) : ℚ) * r ^ (m - 1 - l)) =
      Quantitative.weightedGeometricSum r m := by
  rw [weightedGeometric_eq_sum]
  calc
    _ = ∑ l ∈ Finset.range m, (((m - 1 - l) + 1 : ℕ) : ℚ) * r ^ (m - 1 - l) := by
      apply Finset.sum_congr rfl
      intro l hl
      have : m - l = m - 1 - l + 1 := by have := Finset.mem_range.mp hl; omega
      rw [this]
    _ = _ := Finset.sum_range_reflect (fun j => ((j + 1 : ℕ) : ℚ) * r ^ j) m

/-- Derive the paper's aggregate savings bound directly from the geometric
sphere-cardinality estimates. The aggregate conclusion is no longer a premise. -/
theorem savings_bound_of_geometric_spheres {G : SimpleGraph V} {v a b : V}
    (hlegal : IsLegalSwap G v a b) {q k : ℕ} (hq : 64 ≤ q) (hk : 2 ≤ k)
    (hD : ∀ x, G.dist v x ≤ 2 * k) {Q : ℚ} (hQ : 0 ≤ Q)
    (hL : ∀ l < 2 * k - 1,
      ((Finset.univ.filter (fun x => G.dist b x = l)).card : ℚ) ≤
        Quantitative.endpointFactor q k * Q *
          Quantitative.tailRatio q k ^ (2 * k - 2 - l)) :
    (savings (G.dist v) ((swapGraph G v a b).dist v) : ℚ) ≤
      Quantitative.savingsCoefficient q k * Q := by
  have hs := savings_le_weighted_sphere_bounds hlegal hD
    (fun l => Quantitative.endpointFactor q k * Q *
      Quantitative.tailRatio q k ^ (2 * k - 2 - l)) hL
  have he : (∑ l ∈ Finset.range (2 * k - 1),
      (Quantitative.endpointFactor q k * Q * Quantitative.tailRatio q k ^ (2 * k - 2 - l)) *
        ((2 * k : ℕ) - 1 - l : ℚ)) =
      Quantitative.endpointFactor q k * Q *
        Quantitative.weightedGeometricSum (Quantitative.tailRatio q k) (2 * k - 1) := by
    rw [← reverse_weighted_geometric, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    have hl' := Finset.mem_range.mp hl
    have hc : ((2 * k - 1 - l : ℕ) : ℚ) = ((2 * k : ℕ) - 1 - l : ℚ) := by
      rw [Nat.cast_sub (by omega : l ≤ 2 * k - 1), Nat.cast_sub (by omega : 1 ≤ 2 * k)]
      simp
    have hexp : 2 * k - 1 - 1 - l = 2 * k - 2 - l := by omega
    rw [hc, hexp]
    ring
  rw [he] at hs
  have hr := Quantitative.tail_bounds hq hk
  have hr1 : Quantitative.tailRatio q k < 1 := by linarith
  have ht := Quantitative.weightedGeometric_bound hr.1 hr1 (2 * k - 1)
  have hB : 0 ≤ Quantitative.endpointFactor q k := by
    unfold Quantitative.endpointFactor
    positivity
  have hm := mul_le_mul_of_nonneg_left ht (mul_nonneg hB hQ)
  refine hs.trans ?_
  convert hm using 1
  unfold Quantitative.savingsCoefficient
  ring

end UnboundedSSE

#print axioms UnboundedSSE.sum_truncated_sub_eq_layers
#print axioms UnboundedSSE.savings_le_weighted_sphere_bounds
