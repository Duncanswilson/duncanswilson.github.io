import Quantitative
import Mathlib

namespace UnboundedSSE.Geometry

/-- The short-endpoint estimate in inversion-count form is exactly the
normalized geometric expression used in the swap comparison. -/
theorem endpoint_bound_identity {q k l : ℕ}
    (hq : 2 ≤ q) (hk : 2 ≤ k) (hl : l ≤ 2*k-2) :
    (2:ℚ)^(2*k+1) * (q:ℚ)^(2*k^2) *
        (2/(q:ℚ))^(k*(2*k-l)) =
      Quantitative.endpointFactor q k * ((q^(2*k^2-k):ℕ):ℚ) *
        Quantitative.tailRatio q k ^ (2*k-2-l) := by
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hkk : k ≤ 2*k^2 := by nlinarith
  have hN : 2*k^2 = (2*k^2-k)+k := by omega
  have hL : k*(2*k-l) = 2*k + k*(2*k-2-l) := by
    have hb : 2 ≤ 2*k := by omega
    have hs : 2*k-l = 2+(2*k-2-l) := by omega
    rw [hs]
    ring
  have hbase : (4:ℚ) * q * (2/(q:ℚ))^2 = 16/(q:ℚ) := by
    field_simp
    ring
  have htwo : (2:ℚ)^(2*k+1) = 2 * 4^k := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  rw [hN, hL, htwo, pow_add, pow_add]
  unfold Quantitative.endpointFactor Quantitative.tailRatio
  push_cast
  rw [pow_mul (2/(q:ℚ)) 2 k, pow_mul (2/(q:ℚ)) k (2*k-2-l)]
  have hm : (4:ℚ)^k * (q:ℚ)^k * ((2/(q:ℚ))^2)^k = (16/(q:ℚ))^k := by
    rw [← mul_pow, ← mul_pow, hbase]
  calc
    _ = 2 * ((4:ℚ)^k * (q:ℚ)^k * ((2/(q:ℚ))^2)^k) *
        (q:ℚ)^(2*k^2-k) * ((2/(q:ℚ))^k)^(2*k-2-l) := by ring
    _ = _ := by rw [hm]; simp only [Nat.add_sub_cancel]

end UnboundedSSE.Geometry
