import Geometry.WitnessOrbit

noncomputable section
attribute [local instance] Classical.propDecidable

namespace UnboundedSSE.Geometry.WitnessCount
open Module
variable (K : Type*) [Field K] (n : ℕ)

theorem coordinateSupport_eq_span (C : Set (Fin n)) :
    coordinateSupport K n C =
      Submodule.span K ((Pi.basisFun K (Fin n)) '' C) := by
  ext v
  rw [Module.Basis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Pi.basisFun_repr]
  constructor
  · intro h j hj
    by_contra hn
    exact hj (h j hn)
  · intro h j hj
    by_contra hn
    exact hj (h j hn)

theorem finrank_coordinateSupport (C : Set (Fin n)) :
    finrank K (coordinateSupport K n C) = Fintype.card C := by
  rw [coordinateSupport_eq_span]
  have he : (Pi.basisFun K (Fin n)) '' C =
      Set.range (fun j : C => Pi.basisFun K (Fin n) j.val) := by
    ext v
    simp
  rw [he, finrank_span_eq_card]
  exact (Pi.basisFun K (Fin n)).linearIndependent.comp _ Subtype.val_injective

theorem coordinateSupport_inf (C D : Set (Fin n)) :
    coordinateSupport K n C ⊓ coordinateSupport K n D =
      coordinateSupport K n (C ∩ D) := by
  ext v
  constructor
  · rintro ⟨hc,hd⟩ j hj
    by_cases hC : j ∈ C
    · exact hd j (fun hD => hj ⟨hC,hD⟩)
    · exact hc j hC
  · intro h
    constructor
    · intro j hj
      exact h j (fun hm => hj hm.1)
    · intro j hj
      exact h j (fun hm => hj hm.2)

end UnboundedSSE.Geometry.WitnessCount
