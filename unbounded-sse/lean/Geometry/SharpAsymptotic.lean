import Geometry.GraphOrder

/-! Sharp quadratic logarithmic growth and the GF(64) leading constant.
The actual vertex count is used throughout. The final diameter-ratio theorem
has only the exact-diameter identity as an explicit geometric input. -/

noncomputable section
namespace UnboundedSSE.Geometry
open Filter Topology
open scoped BigOperators

private theorem sum_range_odd (k : ℕ) :
    (∑ i ∈ Finset.range (2*k+1), i) = k*(2*k+1) := by
  rw [Finset.sum_range_id]
  have he : (2*k+1)*(2*k) = 2*(k*(2*k+1)) := by ring
  simp only [Nat.add_sub_cancel]
  rw [he]
  omega

theorem sharp_flagOrder_bounds {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    q^(2*k^2-k) ≤ Consequences.flagOrder q k ∧
      Consequences.flagOrder q k ≤ q^(2*k^2+3*k+1) := by
  have hp : 0<q := by omega
  have hl : ∀ i ∈ Finset.range (2*k+1),
      q^i ≤ ∑ j ∈ Finset.range (i+1), q^j := by
    intro i _
    rw [Finset.sum_range_succ]
    omega
  have hlo := Finset.prod_le_prod
    (fun i (_ : i ∈ Finset.range (2*k+1)) ↦ Nat.zero_le (q^i)) hl
  rw [Finset.prod_pow_eq_pow_sum, sum_range_odd] at hlo
  have hu : ∀ i ∈ Finset.range (2*k+1),
      (∑ j ∈ Finset.range (i+1), q^j) ≤ q^(i+1) := by
    intro i _
    exact Consequences.geometric_sum_le_pow q (i+1) hq
  have hup := Finset.prod_le_prod
    (fun i (_ : i ∈ Finset.range (2*k+1)) ↦ Nat.zero_le (∑ j ∈ Finset.range (i+1), q^j)) hu
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, sum_range_odd] at hup
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hup
  have hExp : k*(2*k+1)+(2*k+1)=2*k^2+3*k+1 := by ring
  rw [hExp] at hup
  constructor
  · unfold Consequences.flagOrder
    apply (Nat.le_div_iff_mul_le (by positivity : 0<(q+1)^k)).mpr
    have hb : q+1≤q^2 := by nlinarith
    have he : 2*k^2-k+2*k = k*(2*k+1) := by
      have hh : k ≤ 2*k^2 := by nlinarith
      omega
    calc
      q^(2*k^2-k)*(q+1)^k ≤ q^(2*k^2-k)*(q^2)^k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb k)
      _ = q^(k*(2*k+1)) := by rw [← Nat.pow_mul, ← Nat.pow_add, he]
      _ ≤ _ := hlo
  · exact (Nat.div_le_self _ _).trans hup

theorem sharp_log_flagOrder_bounds {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (2*(k:ℝ)^2-(k:ℝ))*Real.log (q:ℝ) ≤ Real.log (Consequences.flagOrder q k:ℝ) ∧
    Real.log (Consequences.flagOrder q k:ℝ) ≤
      (2*(k:ℝ)^2+3*(k:ℝ)+1)*Real.log (q:ℝ) := by
  have hb := sharp_flagOrder_bounds hq hk
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hn : (0:ℝ)<Consequences.flagOrder q k := by
    exact_mod_cast Consequences.flagOrder_pos hq hk
  have hl : (q:ℝ)^(2*k^2-k) ≤ Consequences.flagOrder q k := by exact_mod_cast hb.1
  have hu : (Consequences.flagOrder q k:ℝ) ≤ (q:ℝ)^(2*k^2+3*k+1) := by exact_mod_cast hb.2
  have hsub : k ≤ 2*k^2 := by nlinarith
  constructor
  · have hh := Real.log_le_log (by positivity : 0<(q:ℝ)^(2*k^2-k)) hl
    rw [Real.log_pow, Nat.cast_sub hsub] at hh
    push_cast at hh
    exact hh
  · have hh := Real.log_le_log hn hu
    rw [Real.log_pow] at hh
    push_cast at hh
    exact hh

theorem normalized_log_flagOrder_bounds {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (2-(k:ℝ)⁻¹)*Real.log (q:ℝ) ≤
      Real.log (Consequences.flagOrder q k:ℝ)/(k:ℝ)^2 ∧
    Real.log (Consequences.flagOrder q k:ℝ)/(k:ℝ)^2 ≤
      (2+3*(k:ℝ)⁻¹+((k:ℝ)⁻¹)^2)*Real.log (q:ℝ) := by
  have hb := sharp_log_flagOrder_bounds hq hk
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hkn : (k:ℝ)≠0 := ne_of_gt hk'
  constructor
  · calc
      (2-(k:ℝ)⁻¹)*Real.log (q:ℝ) =
          ((2*(k:ℝ)^2-(k:ℝ))*Real.log (q:ℝ))/(k:ℝ)^2 := by
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hb.1 (sq_nonneg _)
  · calc
      _ ≤ ((2*(k:ℝ)^2+3*(k:ℝ)+1)*Real.log (q:ℝ))/(k:ℝ)^2 :=
        div_le_div_of_nonneg_right hb.2 (sq_nonneg _)
      _ = (2+3*(k:ℝ)⁻¹+((k:ℝ)⁻¹)^2)*Real.log (q:ℝ) := by
        field_simp

/-- The leading quadratic coefficient of the logarithm is exactly `2 log q`. -/
theorem tendsto_log_flagOrder_div_sq {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun k : ℕ ↦ Real.log (Consequences.flagOrder q k:ℝ)/(k:ℝ)^2)
      atTop (𝓝 (2*Real.log (q:ℝ))) := by
  have hi : Tendsto (fun k : ℕ ↦ (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun k : ℕ ↦ (2-(k:ℝ)⁻¹)*Real.log (q:ℝ))
      atTop (𝓝 (2*Real.log (q:ℝ))) := by
    simpa using (tendsto_const_nhds.sub hi).mul_const (Real.log (q:ℝ))
  have hu : Tendsto (fun k : ℕ ↦ (2+3*(k:ℝ)⁻¹+((k:ℝ)⁻¹)^2)*Real.log (q:ℝ))
      atTop (𝓝 (2*Real.log (q:ℝ))) := by
    simpa using ((tendsto_const_nhds.add (hi.const_mul 3)).add (hi.pow 2)).mul_const
      (Real.log (q:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    exact (normalized_log_flagOrder_bounds hq hk).1
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    exact (normalized_log_flagOrder_bounds hq hk).2

/-- Sharp logarithmic growth for the actual even-flag vertex set. -/
theorem tendsto_log_natCard_evenFlag_div_sq (K : Type*) [Field K] [Finite K] :
    Tendsto (fun k : ℕ ↦ Real.log (Nat.card (EvenFlag K k):ℝ)/(k:ℝ)^2)
      atTop (𝓝 (2*Real.log (Nat.card K:ℝ))) := by
  simpa only [natCard_evenFlag_eq_flagOrder] using
    tendsto_log_flagOrder_div_sq (field_card_ge_two K)

/-- At q=64, the base-two logarithm has leading coefficient twelve. -/
theorem tendsto_logb_graph64_div_sq :
    Tendsto (fun k : ℕ ↦ Real.logb 2 (Nat.card (EvenFlag GF64 k):ℝ)/(k:ℝ)^2)
      atTop (𝓝 12) := by
  have h := (tendsto_log_natCard_evenFlag_div_sq GF64).div_const (Real.log 2)
  have he : 2*Real.log (Nat.card GF64:ℝ)/Real.log 2 = 12 := by
    rw [GF64_card]
    have h64 : (64:ℝ)=2^6 := by norm_num
    rw [show (Nat.cast 64:ℝ)=64 by norm_num, h64, Real.log_pow]
    have hn : Real.log (2:ℝ)≠0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp
    norm_num
  rw [he] at h
  convert h using 1
  ext k
  rw [Real.logb]
  ring

/-- The numerical diameter `2*k` has the claimed sharp leading constant. -/
theorem tendsto_two_k_div_sqrt_logb_graph64 :
    Tendsto (fun k : ℕ ↦ (2*(k:ℝ))/Real.sqrt (Real.logb 2 (Nat.card (EvenFlag GF64 k):ℝ)))
      atTop (𝓝 (1/Real.sqrt 3)) := by
  have hs := tendsto_logb_graph64_div_sq.sqrt
  have hn : Real.sqrt (12:ℝ)≠0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h := (tendsto_const_nhds (x := (2:ℝ))).div hs hn
  have he : (2:ℝ)/Real.sqrt 12 = 1/Real.sqrt 3 := by
    have h12 : Real.sqrt (12:ℝ)=2*Real.sqrt 3 := by
      rw [show (12:ℝ)=4*3 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
      norm_num
    rw [h12]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  change 2/Real.sqrt (Real.logb 2 (Nat.card (EvenFlag GF64 k):ℝ)/(k:ℝ)^2) = _
  rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hk'.le]
  rw [div_div_eq_mul_div]

/-- Applying the exact diameter theorem gives the paper's actual graph ratio. -/
theorem tendsto_graph64_diameter_ratio
    (hdiam : ∀ k : ℕ, 2 ≤ k → (graph64 k).diam = 2*k) :
    Tendsto (fun k : ℕ ↦ ((graph64 k).diam:ℝ) /
      Real.sqrt (Real.logb 2 (Nat.card (EvenFlag GF64 k):ℝ)))
      atTop (𝓝 (1/Real.sqrt 3)) := by
  apply tendsto_two_k_div_sqrt_logb_graph64.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
  rw [hdiam k hk]
  push_cast
  rfl

end UnboundedSSE.Geometry

#print axioms UnboundedSSE.Geometry.tendsto_log_natCard_evenFlag_div_sq
#print axioms UnboundedSSE.Geometry.tendsto_two_k_div_sqrt_logb_graph64
