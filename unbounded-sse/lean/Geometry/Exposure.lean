import Geometry.Separation
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite independent-column counting

Double-counting lemmas lift a uniform estimate for a single coordinate, with
all other coordinates fixed, to the full finite product sample space. These
are used instead of a measure-theoretic conditional probability formalism.
-/

noncomputable section
namespace UnboundedSSE.Geometry.Separation

/-- A pointwise fiber estimate lifts to the whole product. -/
theorem card_product_event_scaled_le {A B : Type*} [Finite A] [Finite B]
    (P : A → B → Prop) (c : ℕ)
    (h : ∀ a, c * Nat.card {b : B // P a b} ≤ Nat.card B) :
    c * Nat.card {x : A × B // P x.1 x.2} ≤ Nat.card (A × B) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype P), Nat.card_sigma,
    Finset.mul_sum]
  calc
    (∑ a, c * Nat.card {b : B // P a b}) ≤ ∑ _a : A, Nat.card B :=
      Finset.sum_le_sum (fun a _ ↦ h a)
    _ = Nat.card (A × B) := by simp [Nat.card_eq_fintype_card]

/-- Split one coordinate off a finite dependent product and apply a uniform
conditional count. The integer multiplier represents an inverse probability. -/
theorem card_pi_event_scaled_le {ι : Type*} [Finite ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Finite (β i)] (j : ι)
    (P : (∀ i, β i) → Prop) (c : ℕ)
    (h : ∀ rest : (∀ i : {i // i ≠ j}, β i),
      c * Nat.card {b : β j // P ((Equiv.piSplitAt j β).symm (b, rest))} ≤ Nat.card (β j)) :
    c * Nat.card {f : (∀ i, β i) // P f} ≤ Nat.card (∀ i, β i) := by
  classical
  let e := (Equiv.piSplitAt j β).trans (Equiv.prodComm _ _)
  have hs : Nat.card {f : (∀ i, β i) // P f} =
      Nat.card {x : (∀ i : {i // i ≠ j}, β i) × β j // P (e.symm x)} := by
    exact Nat.card_congr (e.subtypeEquiv (by intro f; simp))
  rw [hs, Nat.card_congr e]
  apply card_product_event_scaled_le (fun rest b ↦ P (e.symm (rest, b))) c
  intro rest
  exact h rest

/-- Finite union bound, stated directly as a cardinality inequality. -/
theorem card_exists_le_sum {ι Ω : Type*} [Fintype ι] [Finite Ω]
    (P : ι → Ω → Prop) :
    Nat.card {x : Ω // ∃ i, P i x} ≤ ∑ i, Nat.card {x : Ω // P i x} := by
  classical
  let f : {x : Ω // ∃ i, P i x} → Σ i, {x : Ω // P i x} :=
    fun x ↦ ⟨Classical.choose x.property, x.val, Classical.choose_spec x.property⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : Σ i, {x : Ω // P i x} ↦ z.2.val) h
  have h := Nat.card_le_card_of_injective f hf
  simpa [Nat.card_sigma] using h

#print axioms card_pi_event_scaled_le
#print axioms card_exists_le_sum

end UnboundedSSE.Geometry.Separation
