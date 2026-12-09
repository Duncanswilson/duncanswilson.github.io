import Geometry.PivotSum
import Geometry.Exposure

/-!
# Aggregating the actual first-intersection event bounds

An anchor event costs at most `1/q` of the sample space. The remaining events
are indexed by actual subspace pivots and cost inverse powers of `q`. Their
finite union is therefore at most `(1/q + 1/(q-1))` of the sample space.
-/

noncomputable section
namespace UnboundedSSE.Geometry.Separation

open Module

theorem card_covered_by_anchor_events {ι Ω : Type*} [Fintype ι] [Finite Ω]
    (A T : Ω → Prop) (E : ι → Ω → Prop)
    (hcover : ∀ ω, T ω → A ω ∨ ∃ j, E j ω) :
    Nat.card {ω : Ω // T ω} ≤ Nat.card {ω : Ω // A ω} +
      ∑ j, Nat.card {ω : Ω // E j ω} := by
  classical
  let P : Option ι → Ω → Prop := fun j ω => match j with
    | none => A ω
    | some j => E j ω
  let f : {ω : Ω // T ω} → {ω : Ω // ∃ j, P j ω} := fun ω =>
    ⟨ω.val, by
      rcases hcover ω.val ω.property with ha | ⟨j, hj⟩
      · exact ⟨none, ha⟩
      · exact ⟨some j, hj⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : {ω : Ω // ∃ j, P j ω} => z.val) h
  have h := (Nat.card_le_card_of_injective f hf).trans (card_exists_le_sum P)
  simpa [P, Fintype.sum_option, Nat.add_comm] using h

/-- Convert an integer inverse-probability estimate into its rational form. -/
theorem card_le_inverse_power_mul {Ω : Type*} [Finite Ω] (P : Ω → Prop)
    {q : ℕ} (hq : 0 < q) (m : ℕ)
    (h : q ^ m * Nat.card {ω : Ω // P ω} ≤ Nat.card Ω) :
    (Nat.card {ω : Ω // P ω} : ℚ) ≤ (1 / (q : ℚ)) ^ m * Nat.card Ω := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hp : (0 : ℚ) < (q : ℚ) ^ m := pow_pos hq' m
  have hs : (q : ℚ) ^ m * (Nat.card {ω : Ω // P ω} : ℚ) ≤ Nat.card Ω := by
    exact_mod_cast h
  have hd : (Nat.card {ω : Ω // P ω} : ℚ) ≤ (Nat.card Ω : ℚ) / (q : ℚ) ^ m :=
    (le_div_iff₀ hp).2 (by simpa only [mul_comm] using hs)
  simpa [div_eq_mul_inv, inv_pow, mul_comm] using hd

variable (K : Type*) [Field K] (k : ℕ)

/-- The complete finite union estimate, with explicit event hypotheses. The
actual column-exposure lemmas discharge these hypotheses in the geometric
application. -/
theorem separation_card_bound
    (b : Basis (Fin (2*k+1)) K (Ambient K k)) (W : Submodule K (Ambient K k))
    {Ω : Type*} [Finite Ω] (A T : Ω → Prop) (E : Pivot K k b W → Ω → Prop)
    {q : ℕ} (hq : 2 ≤ q)
    (hcover : ∀ ω, T ω → A ω ∨ ∃ j, E j ω)
    (hanchor : q * Nat.card {ω : Ω // A ω} ≤ Nat.card Ω)
    (hevents : ∀ j : Pivot K k b W,
      q ^ (finrank K W - rankProfile K k b W j.val.val) *
        Nat.card {ω : Ω // E j ω} ≤ Nat.card Ω) :
    (Nat.card {ω : Ω // T ω} : ℚ) ≤
      (1 / (q : ℚ) + 1 / ((q : ℚ) - 1)) * Nat.card Ω := by
  have hqpos : 0 < q := by omega
  have ha := card_le_inverse_power_mul A hqpos 1 (by simpa using hanchor)
  simp only [pow_one] at ha
  have he (j : Pivot K k b W) := card_le_inverse_power_mul (E j) hqpos
    (finrank K W - rankProfile K k b W j.val.val) (hevents j)
  have hu := card_covered_by_anchor_events A T E hcover
  have hu' : (Nat.card {ω : Ω // T ω} : ℚ) ≤
      (Nat.card {ω : Ω // A ω} : ℚ) + ∑ j : Pivot K k b W,
        (Nat.card {ω : Ω // E j ω} : ℚ) := by
    exact_mod_cast hu
  have hs : (∑ j : Pivot K k b W, (Nat.card {ω : Ω // E j ω} : ℚ)) ≤
      (1 / ((q : ℚ) - 1)) * Nat.card Ω := by
    calc
      (∑ j : Pivot K k b W, (Nat.card {ω : Ω // E j ω} : ℚ)) ≤
          ∑ j : Pivot K k b W,
            (1 / (q : ℚ)) ^ (finrank K W - rankProfile K k b W j.val.val) *
              Nat.card Ω := Finset.sum_le_sum (fun j _ => he j)
      _ = (∑ j : Pivot K k b W,
            (1 / (q : ℚ)) ^ (finrank K W - rankProfile K k b W j.val.val)) *
              Nat.card Ω := by rw [Finset.sum_mul]
      _ ≤ (1 / ((q : ℚ) - 1)) * Nat.card Ω :=
        mul_le_mul_of_nonneg_right (pivot_sum_le K k b W hq) (by positivity)
  calc
    (Nat.card {ω : Ω // T ω} : ℚ) ≤
        (Nat.card {ω : Ω // A ω} : ℚ) +
          ∑ j : Pivot K k b W, (Nat.card {ω : Ω // E j ω} : ℚ) := hu'
    _ ≤ (1 / (q : ℚ)) * Nat.card Ω + (1 / ((q : ℚ) - 1)) * Nat.card Ω :=
      add_le_add ha hs
    _ = (1 / (q : ℚ) + 1 / ((q : ℚ) - 1)) * Nat.card Ω := by ring

end UnboundedSSE.Geometry.Separation

#print axioms UnboundedSSE.Geometry.Separation.separation_card_bound
