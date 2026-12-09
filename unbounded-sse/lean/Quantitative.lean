import Std

/-!
# Quantitative strictness estimates for the flag construction

This file proves the rational numerical estimates in Section 6 of
`unbounded.pdf` using only Lean's standard library. It does not assert the
existence of the flag graphs or the geometric endpoint-counting lemmas.
All computations use kernel reduction; there is no `native_decide`.
-/

namespace UnboundedSSE
namespace Quantitative

/-- Fraction of witnesses possibly recovered by one competing odd flag. -/
def separationFraction (q : Nat) : Rat :=
  1 / (q : Rat) + 1 / ((q : Rat) - 1)

/-- Upper bound for `L_(2k-2) / Q`. -/
def endpointFactor (q k : Nat) : Rat :=
  2 * (16 / (q : Rat)) ^ k

/-- Geometric ratio occurring in the shorter-walk endpoint estimates. -/
def tailRatio (q k : Nat) : Rat :=
  (2 / (q : Rat)) ^ k

/-- Lower bound on total worsening, divided by the witness count Q. -/
def lossCoefficient (q k : Nat) : Rat :=
  1 - 2 * separationFraction q - endpointFactor q k

/-- Upper bound on total savings, divided by Q. -/
def savingsCoefficient (q k : Nat) : Rat :=
  endpointFactor q k / (1 - tailRatio q k) ^ 2

private theorem ratio_nonneg {a x : Rat} (ha : 0 ≤ a) (hx : 0 < x) :
    0 ≤ a / x := by
  have hi : 0 ≤ x⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hx)
  have hm := Rat.mul_le_mul_of_nonneg_left ha hi
  simpa [Rat.div_def, Rat.mul_comm] using hm

private theorem ratio_le_constant {a x c b : Rat}
    (ha : 0 ≤ a) (hx : 0 < x) (hcx : c ≤ x) (hc : 0 < c)
    (hab : a ≤ b * c) : a / x ≤ b := by
  have hn : x ≠ 0 := by grind
  have hp : 0 ≤ a / x := ratio_nonneg ha hx
  have hm : (a / x) * x = a := by
    simp [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel x hn]
  have hmul := Rat.mul_le_mul_of_nonneg_left hcx hp
  have : (a / x) * c ≤ b * c := by grind
  exact Rat.le_of_mul_le_mul_right this hc

/-- A nonnegative number at most c≤1 has every power of exponent ≥2 at most c². -/
theorem pow_le_square {x c : Rat} {k : Nat}
    (hx : 0 ≤ x) (hxc : x ≤ c) (hc : c ≤ 1) (hk : 2 ≤ k) :
    x ^ k ≤ c ^ 2 := by
  have hc0 : 0 ≤ c := by grind
  have hx1 : x ≤ 1 := by grind
  have hbase : x ^ 2 ≤ c ^ 2 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hxc hx
    have h2 := Rat.mul_le_mul_of_nonneg_left hxc hc0
    simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul] at *
    grind
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [hm]
  clear hm
  induction m with
  | zero => simpa using hbase
  | succ m ih =>
    rw [Nat.add_succ, Rat.pow_succ]
    have hp : 0 ≤ x ^ (2 + m) := Rat.pow_nonneg hx
    have hs := Rat.mul_le_mul_of_nonneg_left hx1 hp
    have : x ^ (2 + m) * x ≤ x ^ (2 + m) := by simpa using hs
    exact Rat.le_trans this ih

/-- Uniform separation estimate when q≥64. -/
theorem separation_le {q : Nat} (hq : 64 ≤ q) :
    separationFraction q ≤ (1 : Rat) / 64 + 1 / 63 := by
  have hq' : (64 : Rat) ≤ (q : Rat) := Rat.natCast_le_natCast.mpr hq
  have hp : 0 < (q : Rat) := by grind
  have hp' : 0 < (q : Rat) - 1 := by grind
  have h1 : (1 : Rat) / (q : Rat) ≤ 1 / 64 :=
    ratio_le_constant (by decide +kernel) hp hq' (by decide +kernel)
      (by decide +kernel)
  have h63 : (63 : Rat) ≤ (q : Rat) - 1 := by grind
  have h2 : (1 : Rat) / ((q : Rat) - 1) ≤ 1 / 63 :=
    ratio_le_constant (by decide +kernel) hp' h63 (by decide +kernel)
      (by decide +kernel)
  unfold separationFraction
  grind

/-- The endpoint error term is at most 1/8, uniformly for q≥64 and k≥2. -/
theorem endpoint_le {q k : Nat} (hq : 64 ≤ q) (hk : 2 ≤ k) :
    endpointFactor q k ≤ (1 : Rat) / 8 := by
  have hq' : (64 : Rat) ≤ (q : Rat) := Rat.natCast_le_natCast.mpr hq
  have hp : 0 < (q : Rat) := by grind
  have h0 : 0 ≤ (16 : Rat) / (q : Rat) := ratio_nonneg (by decide +kernel) hp
  have h1 : (16 : Rat) / (q : Rat) ≤ 1 / 4 :=
    ratio_le_constant (by decide +kernel) hp hq' (by decide +kernel)
      (by decide +kernel)
  have hpow := pow_le_square h0 h1 (show (1 : Rat)/4 ≤ 1 by decide +kernel) hk
  have hm := Rat.mul_le_mul_of_nonneg_left hpow (show (0 : Rat) ≤ 2 by decide +kernel)
  unfold endpointFactor
  grind

/-- The geometric ratio is nonnegative and at most 1/1024. -/
theorem tail_bounds {q k : Nat} (hq : 64 ≤ q) (hk : 2 ≤ k) :
    0 ≤ tailRatio q k ∧ tailRatio q k ≤ (1 : Rat) / 1024 := by
  have hq' : (64 : Rat) ≤ (q : Rat) := Rat.natCast_le_natCast.mpr hq
  have hp : 0 < (q : Rat) := by grind
  have h0 : 0 ≤ (2 : Rat) / (q : Rat) := ratio_nonneg (by decide +kernel) hp
  have h1 : (2 : Rat) / (q : Rat) ≤ 1 / 32 :=
    ratio_le_constant (by decide +kernel) hp hq' (by decide +kernel)
      (by decide +kernel)
  have hpow := pow_le_square h0 h1 (show (1 : Rat)/32 ≤ 1 by decide +kernel) hk
  unfold tailRatio
  constructor
  · exact Rat.pow_nonneg h0
  · grind

/-- The stated strict 0.8 lower bound for worsening holds at every admissible parameter. -/
theorem loss_gt_four_fifths {q k : Nat} (hq : 64 ≤ q) (hk : 2 ≤ k) :
    (4 : Rat) / 5 < lossCoefficient q k := by
  have he := separation_le hq
  have hb := endpoint_le hq hk
  have hn : (4 : Rat)/5 < 1 - 2 * (1/64 + 1/63) - 1/8 := by decide +kernel
  unfold lossCoefficient
  grind

/-- The stated strict 0.13 upper bound for all savings holds uniformly. -/
theorem savings_lt_thirteen_hundredths {q k : Nat}
    (hq : 64 ≤ q) (hk : 2 ≤ k) :
    savingsCoefficient q k < (13 : Rat) / 100 := by
  have hb := endpoint_le hq hk
  have hr := tail_bounds hq hk
  have hs : (1023 : Rat)/1024 ≤ 1 - tailRatio q k := by grind
  have hs0 : (0 : Rat) < 1 - tailRatio q k := by grind
  have hsq0 : (0 : Rat) < (1 - tailRatio q k)^2 := Rat.pow_pos hs0
  have h1 := Rat.mul_le_mul_of_nonneg_right hs
    (show (0 : Rat) ≤ 1023/1024 by decide +kernel)
  have h2 := Rat.mul_le_mul_of_nonneg_left hs (Rat.le_of_lt hs0)
  have hsq : ((1023 : Rat)/1024)^2 ≤ (1 - tailRatio q k)^2 := by
    simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
    grind
  have hmul := Rat.mul_le_mul_of_nonneg_left hsq
    (show (0 : Rat) ≤ 13/100 by decide +kernel)
  have hn : (1 : Rat)/8 < (13/100) * (1023/1024)^2 := by decide +kernel
  unfold savingsCoefficient
  apply (Rat.div_lt_iff hsq0).mpr
  grind

/-- The aggregate loss coefficient is strictly larger than the savings coefficient. -/
theorem savings_lt_loss {q k : Nat} (hq : 64 ≤ q) (hk : 2 ≤ k) :
    savingsCoefficient q k < lossCoefficient q k := by
  have hl := loss_gt_four_fifths hq hk
  have hs := savings_lt_thirteen_hundredths hq hk
  grind


/-- A uniform gap of 0.67 remains between the two coefficients. -/
theorem coefficient_gap {q k : Nat} (hq : 64 ≤ q) (hk : 2 ≤ k) :
    (67 : Rat)/100 < lossCoefficient q k - savingsCoefficient q k := by
  have hl := loss_gt_four_fifths hq hk
  have hs := savings_lt_thirteen_hundredths hq hk
  grind

/-- Once the geometric counting lemmas give these two bounds, a positive Q yields
strictly greater total worsening than total savings. This theorem is numerical;
it does not assume or assert that the geometric counting lemmas have been formalized. -/
theorem strict_comparison {q k : Nat} (hq : 64 ≤ q) (hk : 2 ≤ k)
    {Q worsening savings : Rat} (hQ : 0 < Q)
    (hw : lossCoefficient q k * Q ≤ worsening)
    (hs : savings ≤ savingsCoefficient q k * Q) : savings < worsening := by
  have hgap := Rat.mul_lt_mul_of_pos_right (savings_lt_loss hq hk) hQ
  grind


def weightedGeometricSum (r : Rat) : Nat → Rat
| 0 => 0
| m+1 => weightedGeometricSum r m + ((m+1 : Nat) : Rat) * r^m

theorem weightedGeometric_identity (r : Rat) (m : Nat) :
 (1-r)^2 * weightedGeometricSum r m = 1-r^m*(1+(m:Rat)*(1-r)) := by
 induction m with
 | zero => simp [weightedGeometricSum]; grind
 | succ m ih =>
  simp only [weightedGeometricSum, Rat.pow_succ, Rat.pow_zero, Rat.one_mul,
    Rat.natCast_add, Rat.natCast_ofNat] at *
  grind

theorem weightedGeometric_bound {r : Rat} (hr : 0 ≤ r) (hr1 : r < 1) (m : Nat) :
 weightedGeometricSum r m ≤ 1/(1-r)^2 := by
 have hd : 0 < 1-r := by grind
 have hD : 0 < (1-r)^2 := Rat.pow_pos hd
 have hDn : (1-r)^2 ≠ 0 := by
  intro h
  rw [h] at hD
  exact (by decide +kernel : ¬ (0 : Rat) < 0) hD
 have hm : 0 ≤ (m:Rat) := Rat.natCast_nonneg
 have hmul := Rat.mul_le_mul_of_nonneg_left hm (Rat.le_of_lt hd)
 have hf : 0 ≤ 1 + (m:Rat)*(1-r) := by grind
 have hpower : 0 ≤ r^m := Rat.pow_nonneg hr
 have htail := Rat.mul_le_mul_of_nonneg_left hf hpower
 have hid := weightedGeometric_identity r m
 have hprod : (1-r)^2 * weightedGeometricSum r m ≤ 1 := by grind
 have hcancel : (1-r)^2 * (1 / (1-r)^2) = 1 := by
  simp [Rat.div_def, Rat.mul_inv_cancel _ hDn]
 apply Rat.le_of_mul_le_mul_left (c := (1-r)^2) _ hD
 grind


/-- The entire finite weighted geometric series appearing in the savings count
is below 0.13, for any number of terms. -/
theorem weighted_endpoint_savings_lt {q k : Nat} (hq : 64 ≤ q) (hk : 2 ≤ k)
    (m : Nat) :
    endpointFactor q k * weightedGeometricSum (tailRatio q k) m < (13 : Rat)/100 := by
  have hr := tail_bounds hq hk
  have hr1 : tailRatio q k < 1 := by grind
  have hseries := weightedGeometric_bound hr.1 hr1 m
  have hp : 0 < (q : Rat) := by
    have hq' : (64 : Rat) ≤ (q : Rat) := Rat.natCast_le_natCast.mpr hq
    grind
  have hbase : 0 ≤ (16 : Rat)/(q : Rat) := ratio_nonneg (by decide +kernel) hp
  have hpow : 0 ≤ ((16 : Rat)/(q : Rat))^k := Rat.pow_nonneg hbase
  have hm := Rat.mul_le_mul_of_nonneg_left hpow (show (0 : Rat) ≤ 2 by decide +kernel)
  have hB : 0 ≤ endpointFactor q k := by
    unfold endpointFactor
    simpa using hm
  have hscaled := Rat.mul_le_mul_of_nonneg_left hseries hB
  have heq : endpointFactor q k * (1 / (1-tailRatio q k)^2) = savingsCoefficient q k := by
    simp [savingsCoefficient, Rat.div_def]
  rw [heq] at hscaled
  have hstrict := savings_lt_thirteen_hundredths hq hk
  grind

#print axioms savings_lt_loss
#print axioms strict_comparison
#print axioms weighted_endpoint_savings_lt

end Quantitative
end UnboundedSSE
