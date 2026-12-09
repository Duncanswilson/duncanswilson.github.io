import Geometry.GraphDegree
import Geometry.Gallery

/-! Exact multiplicities of full completions of actual half-flags. -/

noncomputable section
namespace UnboundedSSE.Geometry
open Module

variable (K : Type*) [Field K] (k : ℕ)

theorem fullFlag_ext_parts (F H : FullFlag K k)
    (he : fullEven K k F = fullEven K k H)
    (ho : fullOdd K k F = fullOdd K k H) : F = H := by
  apply DegreeDiameter.compatible_unique
    (P := DegreeDiameter.PartialFlag.ofComplete 0 H)
    (Q := DegreeDiameter.PartialFlag.ofComplete 1 H)
  · exact upstream_parts_eq_of_fullEven_eq K k F H he
  · exact upstream_parts_eq_of_fullOdd_eq K k F H ho
  · rfl
  · rfl

def evenCompletionFiberEquiv (P : EvenFlag K k) :
    {F : FullFlag K k // fullEven K k F = P} ≃
      {Q : OddFlag K k // Compatible K k P Q} where
  toFun F := ⟨fullOdd K k F.val, by
    simpa only [F.property] using compatible_full_parts K k F.val⟩
  invFun Q := ⟨completePair K k Q.property, fullEven_completePair K k Q.property⟩
  left_inv F := by
    apply Subtype.ext
    apply fullFlag_ext_parts K k
    · simpa only [fullEven_completePair] using F.property.symm
    · simp only [fullOdd_completePair]
  right_inv Q := Subtype.ext (fullOdd_completePair K k Q.property)

def oddCompletionFiberEquiv (Q : OddFlag K k) :
    {F : FullFlag K k // fullOdd K k F = Q} ≃
      {P : EvenFlag K k // Compatible K k P Q} where
  toFun F := ⟨fullEven K k F.val, by
    simpa only [F.property] using compatible_full_parts K k F.val⟩
  invFun P := ⟨completePair K k P.property, fullOdd_completePair K k P.property⟩
  left_inv F := by
    apply Subtype.ext
    apply fullFlag_ext_parts K k
    · simp only [fullEven_completePair]
    · simpa only [fullOdd_completePair] using F.property.symm
  right_inv P := Subtype.ext (fullEven_completePair K k P.property)

def compatiblePolarityEquiv (Q : OddFlag K k) :
    {P : EvenFlag K k // Compatible K k P Q} ≃
      {R : OddFlag K k // Compatible K k (starOdd K k Q) R} where
  toFun P := ⟨starEven K k P.val, compatible_polarity K k P.property⟩
  invFun R := ⟨starOdd K k R.val, by
    have h := compatible_polarity K k R.property
    simpa only [starEven_starOdd] using h⟩
  left_inv P := Subtype.ext (starOdd_starEven K k P.val)
  right_inv R := Subtype.ext (starEven_starOdd K k R.val)

theorem natCard_compatible_even [Finite K] (Q : OddFlag K k) :
    Nat.card {P : EvenFlag K k // Compatible K k P Q} = (Nat.card K+1)^k := by
  rw [Nat.card_congr (compatiblePolarityEquiv K k Q), natCard_compatible_odd]

theorem natCard_evenCompletionFiber [Finite K] (P : EvenFlag K k) :
    Nat.card {F : FullFlag K k // fullEven K k F = P} = (Nat.card K+1)^k := by
  rw [Nat.card_congr (evenCompletionFiberEquiv K k P), natCard_compatible_odd]

theorem natCard_oddCompletionFiber [Finite K] (Q : OddFlag K k) :
    Nat.card {F : FullFlag K k // fullOdd K k F = Q} = (Nat.card K+1)^k := by
  rw [Nat.card_congr (oddCompletionFiberEquiv K k Q), natCard_compatible_even]

/-- Restricting a function to the preimage of a set splits into its fibers. -/
def preimageSigmaFiberEquiv {α β : Type*} (f : α → β) (E : Set β) :
    {x : α // f x ∈ E} ≃ Σ y : E, {x : α // f x = y.val} where
  toFun x := ⟨⟨f x.val, x.property⟩, ⟨x.val, rfl⟩⟩
  invFun y := ⟨y.2.val, by rw [y.2.property]; exact y.1.property⟩
  left_inv x := rfl
  right_inv := by
    rintro ⟨⟨y, hy⟩, x, hx⟩
    change f x = y at hx
    subst y
    rfl

theorem natCard_evenCompletions_of_set [Finite K] (E : Set (EvenFlag K k)) :
    Nat.card {F : FullFlag K k // fullEven K k F ∈ E} =
      Nat.card E * (Nat.card K+1)^k := by
  let : Fintype E := Fintype.ofFinite E
  calc
    Nat.card {F : FullFlag K k // fullEven K k F ∈ E} =
        Nat.card (Σ P : E, {F : FullFlag K k // fullEven K k F = P.val}) :=
      Nat.card_congr (preimageSigmaFiberEquiv (fullEven K k) E)
    _ = ∑ P : E, Nat.card {F : FullFlag K k // fullEven K k F = P.val} := Nat.card_sigma
    _ = ∑ _P : E, (Nat.card K+1)^k := by
      apply Finset.sum_congr rfl
      intro P _
      exact natCard_evenCompletionFiber K k P.val
    _ = Nat.card E * (Nat.card K+1)^k := by simp [Nat.card_eq_fintype_card]

theorem natCard_oddCompletions_of_set [Finite K] (E : Set (OddFlag K k)) :
    Nat.card {F : FullFlag K k // fullOdd K k F ∈ E} =
      Nat.card E * (Nat.card K+1)^k := by
  let : Fintype E := Fintype.ofFinite E
  calc
    Nat.card {F : FullFlag K k // fullOdd K k F ∈ E} =
        Nat.card (Σ Q : E, {F : FullFlag K k // fullOdd K k F = Q.val}) :=
      Nat.card_congr (preimageSigmaFiberEquiv (fullOdd K k) E)
    _ = ∑ Q : E, Nat.card {F : FullFlag K k // fullOdd K k F = Q.val} := Nat.card_sigma
    _ = ∑ _Q : E, (Nat.card K+1)^k := by
      apply Finset.sum_congr rfl
      intro Q _
      exact natCard_oddCompletionFiber K k Q.val
    _ = Nat.card E * (Nat.card K+1)^k := by simp [Nat.card_eq_fintype_card]

theorem exists_fullFlag_extends (x : IncidenceVertex K k) :
    ∃ F : FullFlag K k, Extends K k F x := by
  cases x with
  | inl P => exact ⟨completeEven K k P, fullEven_completeEven K k P⟩
  | inr Q => exact ⟨completeOdd K k Q, fullOdd_completeOdd K k Q⟩

#print axioms natCard_evenCompletionFiber
#print axioms natCard_oddCompletionFiber
#print axioms natCard_evenCompletions_of_set
#print axioms natCard_oddCompletions_of_set

end UnboundedSSE.Geometry
