import Geometry.Routing
import Geometry.GF64
import Vendor.DegreeDiameter.ExactOrder
import Consequences

/-!
# Exact cardinality of the actual graph vertices

We identify the rank-indexed half-flags used in this project with the partial
flags in the attributed upstream enumeration. This connects the exact
q-factorial formula to the actual vertices of `foldedGraph` and `graph64`.
-/

noncomputable section
namespace UnboundedSSE.Geometry
open Module

variable (K : Type*) [Field K] (k : ℕ)

abbrev UpstreamEvenFlag :=
  DegreeDiameter.EvenPartialFlag (K := K) (V := Ambient K k) (n := 2*k+1)

theorem fullEven_eq_of_upstream_parts_eq (F H : FullFlag K k)
    (h : DegreeDiameter.PartialFlag.ofComplete 0 F =
      DegreeDiameter.PartialFlag.ofComplete 0 H) :
    fullEven K k F = fullEven K k H := by
  apply HalfFlag.ext K k
  intro i
  have hfun := congrArg Subtype.val h
  have hi := congrFun hfun (⟨2*i.val+2, by omega⟩ : Fin (2*k+2))
  simpa only [DegreeDiameter.PartialFlag.ofComplete_val,
    DegreeDiameter.flagPart, show (2*i.val+2)%2 = 0 by omega,
    Nat.zero_mod, if_pos rfl, ite_true, fullEven] using hi

theorem upstream_parts_eq_of_fullEven_eq (F H : FullFlag K k)
    (h : fullEven K k F = fullEven K k H) :
    DegreeDiameter.PartialFlag.ofComplete 0 F =
      DegreeDiameter.PartialFlag.ofComplete 0 H := by
  apply Subtype.ext
  funext r
  change (if r.val%2 = 0%2 then F r else ⊥) =
    (if r.val%2 = 0%2 then H r else ⊥)
  by_cases he : r.val%2 = 0
  · simp only [Nat.zero_mod, he, ↓reduceIte]
    by_cases hr : r.val = 0
    · have hz : r = 0 := Fin.ext hr
      rw [hz, F.space_zero, H.space_zero]
    · let i : Fin k := ⟨r.val/2-1, by have := r.isLt; omega⟩
      have hi : 2*i.val+2 = r.val := by dsimp [i]; omega
      have hs := congrArg (fun P : EvenFlag K k ↦ P.subspace i) h
      change F ⟨2*i.val+2, _⟩ = H ⟨2*i.val+2, _⟩ at hs
      have heq : (⟨2*i.val+2, by have := i.isLt; omega⟩ : Fin (2*k+2)) = r :=
        Fin.ext hi
      simpa only [heq] using hs
  · simp only [Nat.zero_mod, he, ↓reduceIte]

def toUpstreamEven (P : EvenFlag K k) : UpstreamEvenFlag K k :=
  DegreeDiameter.PartialFlag.ofComplete 0 (completeEven K k P)

def fromUpstreamEven (P : UpstreamEvenFlag K k) : EvenFlag K k :=
  fullEven K k (Classical.choose P.property)

theorem fromUpstreamEven_ofComplete (F : FullFlag K k) :
    fromUpstreamEven K k (DegreeDiameter.PartialFlag.ofComplete 0 F) =
      fullEven K k F := by
  apply fullEven_eq_of_upstream_parts_eq
  apply Subtype.ext
  exact Classical.choose_spec (DegreeDiameter.PartialFlag.ofComplete 0 F).property

theorem toUpstreamEven_fullEven (F : FullFlag K k) :
    toUpstreamEven K k (fullEven K k F) =
      DegreeDiameter.PartialFlag.ofComplete 0 F := by
  apply upstream_parts_eq_of_fullEven_eq
  exact fullEven_completeEven K k _

/-- The exact equivalence between the two representations of even partial flags. -/
def evenFlagEquivUpstream : EvenFlag K k ≃ UpstreamEvenFlag K k where
  toFun := toUpstreamEven K k
  invFun := fromUpstreamEven K k
  left_inv P := by
    rw [toUpstreamEven, fromUpstreamEven_ofComplete, fullEven_completeEven]
  right_inv P := by
    obtain ⟨F, hF⟩ := P.property
    have hp : DegreeDiameter.PartialFlag.ofComplete 0 F = P := Subtype.ext hF
    rw [← hp, fromUpstreamEven_ofComplete, toUpstreamEven_fullEven]

/-- Exact vertex count in q-factorial form. -/
theorem natCard_evenFlag_eq_qFactorial_div [Finite K] :
    Nat.card (EvenFlag K k) = DegreeDiameter.qFactorial (Nat.card K) (2*k+1) /
      (Nat.card K+1)^k := by
  rw [Nat.card_congr (evenFlagEquivUpstream K k)]
  exact DegreeDiameter.natCard_evenPartialFlag_eq_qFactorial_div k (by simp [Ambient])

/-- The actual graph order equals the arithmetic expression used in the
logarithmic size estimates. -/
theorem natCard_evenFlag_eq_flagOrder [Finite K] :
    Nat.card (EvenFlag K k) = Consequences.flagOrder (Nat.card K) k := by
  rw [natCard_evenFlag_eq_qFactorial_div, DegreeDiameter.qFactorial_eq_prod_range]
  rfl

/-- In particular this is the order of the concrete characteristic-two family. -/
theorem natCard_graph64_vertices :
    Nat.card (EvenFlag GF64 k) = Consequences.flagOrder 64 k := by
  rw [natCard_evenFlag_eq_flagOrder, GF64_card]

theorem field_card_ge_two [Finite K] : 2 ≤ Nat.card K := by
  let : Fintype K := Fintype.ofFinite K
  simpa only [Nat.card_eq_fintype_card] using
    (Nat.succ_le_of_lt (Fintype.one_lt_card : 1 < Fintype.card K))

/-- Quadratic exponential growth for the actual finite vertex set. -/
theorem natCard_evenFlag_bounds [Finite K] (hk : 1 ≤ k) :
    (Nat.card K)^(k^2) ≤ Nat.card (EvenFlag K k) ∧
      Nat.card (EvenFlag K k) ≤ (Nat.card K)^((2*k+1)^2) := by
  have hq : 2 ≤ Nat.card K := field_card_ge_two K
  rw [natCard_evenFlag_eq_flagOrder]
  exact ⟨Consequences.pow_square_le_flagOrder hq hk,
    Consequences.flagOrder_le_pow_square hq⟩

/-- The actual vertex-count logarithm is quadratic in the rank parameter. -/
theorem log_natCard_evenFlag_bounds [Finite K] (hk : 1 ≤ k) :
    (k:ℝ)^2 * Real.log (Nat.card K : ℝ) ≤ Real.log (Nat.card (EvenFlag K k) : ℝ) ∧
    Real.log (Nat.card (EvenFlag K k) : ℝ) ≤
      (2*(k:ℝ)+1)^2 * Real.log (Nat.card K : ℝ) := by
  have hq : 2 ≤ Nat.card K := field_card_ge_two K
  rw [natCard_evenFlag_eq_flagOrder]
  exact ⟨Consequences.log_flagOrder_ge hq hk, Consequences.log_flagOrder_le hq hk⟩

/-- Explicit square-root-logarithmic constants for the actual graph order,
once its exact diameter `2*k` is established. -/
theorem actual_order_diameter_sqrt_log_bounds [Finite K] (hk : 1 ≤ k)
    {D : ℕ} (hD : D = 2*k) :
    (2/3:ℝ) * Real.sqrt (Real.log (Nat.card (EvenFlag K k):ℝ)) /
      Real.sqrt (Real.log (Nat.card K:ℝ)) ≤ D ∧
    (D:ℝ) ≤ 2 * Real.sqrt (Real.log (Nat.card (EvenFlag K k):ℝ)) /
      Real.sqrt (Real.log (Nat.card K:ℝ)) := by
  rw [natCard_evenFlag_eq_flagOrder]
  exact Consequences.diameter_sqrt_log_bounds (field_card_ge_two K) hk hD

#print axioms natCard_evenFlag_eq_flagOrder
#print axioms natCard_graph64_vertices
#print axioms actual_order_diameter_sqrt_log_bounds

end UnboundedSSE.Geometry
