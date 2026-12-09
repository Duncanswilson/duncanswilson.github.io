import Mathlib

namespace UnboundedSSE.Consequences

/-- The number of complete flags divided by the number of completions of an even flag.
This arithmetic definition does not prove that it equals the number of vertices of the geometric graph. -/
def flagOrder (q k : ℕ) : ℕ :=
  (∏ i ∈ Finset.range (2*k+1), ∑ j ∈ Finset.range (i+1), q^j) / (q+1)^k

theorem geometric_sum_le_pow (q n : ℕ) (hq : 2 ≤ q) :
    (∑ j ∈ Finset.range n, q^j) ≤ q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ]
    calc
      (∑ j ∈ Finset.range n, q^j) + q^n ≤ q^n + q^n := Nat.add_le_add_right ih _
      _ = q^n * 2 := by omega
      _ ≤ q^n * q := Nat.mul_le_mul_left _ hq

theorem flagOrder_le_pow_square {q k : ℕ} (hq : 2 ≤ q) :
    flagOrder q k ≤ q^((2*k+1)^2) := by
  have hp : 0 < q := by omega
  have hb : ∀ i ∈ Finset.range (2*k+1),
      (∑ j ∈ Finset.range (i+1), q^j) ≤ q^(2*k+1) := by
    intro i hi
    exact le_trans (geometric_sum_le_pow q (i+1) hq)
      (Nat.pow_le_pow_right hp (by simpa using hi))
  have hprod := Finset.prod_le_prod
    (fun i (_ : i ∈ Finset.range (2*k+1)) => Nat.zero_le (∑ j ∈ Finset.range (i+1), q^j)) hb
  simp only [Finset.prod_const, Finset.card_range, ← Nat.pow_mul] at hprod
  unfold flagOrder
  exact le_trans (Nat.div_le_self _ _) (by simpa [pow_two] using hprod)

/-- A coarse lower estimate, sufficient to show quadratic growth of the logarithm. -/
theorem pow_square_le_flagOrder {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    q^(k^2) ≤ flagOrder q k := by
  have hp : 0 < q := by omega
  have hb : ∀ i ∈ Finset.range (2*k+1),
      q^i ≤ (∑ j ∈ Finset.range (i+1), q^j) := by
    intro i _
    rw [Finset.sum_range_succ]
    omega
  have hprod := Finset.prod_le_prod (fun i (_ : i ∈ Finset.range (2*k+1)) => Nat.zero_le (q^i)) hb
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id] at hprod
  have hexp : (2*k+1)*(2*k+1-1)/2 = k*(2*k+1) := by
    have he : (2*k+1)*(2*k) = 2*(k*(2*k+1)) := by ring
    simp only [Nat.add_sub_cancel]
    rw [he]
    omega
  rw [hexp] at hprod
  have hbase : q+1 ≤ q^2 := by nlinarith
  have he : k^2+2*k ≤ k*(2*k+1) := by nlinarith
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < (q+1)^k)).2
  calc
    q^(k^2)*(q+1)^k ≤ q^(k^2)*(q^2)^k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase k)
    _ = q^(k^2+2*k) := by rw [← Nat.pow_mul, Nat.pow_add]
    _ ≤ q^(k*(2*k+1)) := Nat.pow_le_pow_right hp he
    _ ≤ _ := hprod

theorem flagOrder_pos {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    0 < flagOrder q k :=
  lt_of_lt_of_le (by positivity) (pow_square_le_flagOrder hq hk)

/-- The exact flag-order expression has logarithm at most a quadratic polynomial. -/
theorem log_flagOrder_le {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    Real.log (flagOrder q k : ℝ) ≤ ((2*(k:ℝ)+1)^2) * Real.log (q:ℝ) := by
  have hn : (0:ℝ) < flagOrder q k := by exact_mod_cast flagOrder_pos hq hk
  have hb : (flagOrder q k:ℝ) ≤ (q:ℝ)^((2*k+1)^2) := by
    exact_mod_cast flagOrder_le_pow_square (k:=k) hq
  calc
    Real.log (flagOrder q k : ℝ) ≤ Real.log ((q:ℝ)^((2*k+1)^2)) :=
      Real.log_le_log hn hb
    _ = ((2*(k:ℝ)+1)^2) * Real.log (q:ℝ) := by
      rw [Real.log_pow]
      push_cast
      rfl

/-- The logarithm is also at least quadratic in the rank parameter. -/
theorem log_flagOrder_ge {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (k:ℝ)^2 * Real.log (q:ℝ) ≤ Real.log (flagOrder q k : ℝ) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hb : (q:ℝ)^(k^2) ≤ (flagOrder q k:ℝ) := by
    exact_mod_cast pow_square_le_flagOrder hq hk
  calc
    (k:ℝ)^2 * Real.log (q:ℝ) = Real.log ((q:ℝ)^(k^2)) := by
      rw [Real.log_pow]
      push_cast
      rfl
    _ ≤ Real.log (flagOrder q k : ℝ) := Real.log_le_log (by positivity) hb

/-- The corresponding lower square-root estimate. -/
theorem sqrt_log_flagOrder_ge {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (k:ℝ) * Real.sqrt (Real.log (q:ℝ)) ≤
      Real.sqrt (Real.log (flagOrder q k : ℝ)) := by
  calc
    (k:ℝ) * Real.sqrt (Real.log (q:ℝ)) =
        Real.sqrt ((k:ℝ)^2 * Real.log (q:ℝ)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ ≤ Real.sqrt (Real.log (flagOrder q k : ℝ)) :=
      Real.sqrt_le_sqrt (log_flagOrder_ge hq hk)

/-- In particular, the order formula and diameter `2*k` imply a square-root logarithmic
lower bound. This theorem makes no assertion that any graph has been constructed. -/
theorem sqrt_log_flagOrder_le {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    Real.sqrt (Real.log (flagOrder q k : ℝ)) ≤
      (2*(k:ℝ)+1) * Real.sqrt (Real.log (q:ℝ)) := by
  calc
    Real.sqrt (Real.log (flagOrder q k : ℝ)) ≤
        Real.sqrt (((2*(k:ℝ)+1)^2) * Real.log (q:ℝ)) :=
      Real.sqrt_le_sqrt (log_flagOrder_le hq hk)
    _ = (2*(k:ℝ)+1) * Real.sqrt (Real.log (q:ℝ)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- A uniform constant for the lower bound, with `D = 2*k`. -/
theorem sqrt_log_flagOrder_le_diameter {q k D : ℕ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hD : D = 2*k) :
    Real.sqrt (Real.log (flagOrder q k : ℝ)) ≤
      (3/2:ℝ) * (D:ℝ) * Real.sqrt (Real.log (q:ℝ)) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hD' : (D:ℝ) = 2*(k:ℝ) := by exact_mod_cast hD
  refine (sqrt_log_flagOrder_le hq hk).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [hD']
  linarith

/-- Explicit constants for `D = Θ(sqrt(log n))`, conditional on the diameter and order
formulas. The parameter `q` is fixed in such an asymptotic interpretation. -/
theorem diameter_sqrt_log_bounds {q k D : ℕ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hD : D = 2*k) :
    (2/3:ℝ) * Real.sqrt (Real.log (flagOrder q k:ℝ)) / Real.sqrt (Real.log (q:ℝ)) ≤ D ∧
    (D:ℝ) ≤ 2 * Real.sqrt (Real.log (flagOrder q k:ℝ)) / Real.sqrt (Real.log (q:ℝ)) := by
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hs : 0 < Real.sqrt (Real.log (q:ℝ)) := Real.sqrt_pos.2 (Real.log_pos hq')
  have hD' : (D:ℝ) = 2*(k:ℝ) := by exact_mod_cast hD
  constructor
  · apply (div_le_iff₀ hs).2
    have hb := sqrt_log_flagOrder_le_diameter hq hk hD
    nlinarith
  · apply (le_div_iff₀ hs).2
    have hb := sqrt_log_flagOrder_ge hq hk
    rw [hD']
    nlinarith

/-- If a family really has diameter `2*k` for every `k ≥ 2`, its diameters are
unbounded. Existence of that family is an explicit hypothesis. -/
theorem unbounded_diameters_of_family {Object : Type*} (diameter : Object → ℕ)
    (family : ∀ k : ℕ, 2 ≤ k → ∃ G : Object, diameter G = 2*k) :
    ∀ bound : ℕ, ∃ G : Object, bound < diameter G := by
  intro bound
  obtain ⟨G, hG⟩ := family (bound+2) (by omega)
  exact ⟨G, by omega⟩

#print axioms flagOrder_le_pow_square
#print axioms pow_square_le_flagOrder
#print axioms sqrt_log_flagOrder_le_diameter
#print axioms diameter_sqrt_log_bounds
#print axioms unbounded_diameters_of_family

end UnboundedSSE.Consequences
