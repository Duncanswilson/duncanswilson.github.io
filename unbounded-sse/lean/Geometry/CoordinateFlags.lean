import Geometry.Flags

/-!
# Nonemptiness and coordinate flags

The flag graph has actual vertices: these are the standard coordinate flags.
Their prescribed subspace dimensions are proved from linear independence.
-/

noncomputable section

namespace UnboundedSSE.Geometry

open Module Submodule

variable (K : Type*) [Field K] (k : ℕ)

/-- The span of the first `r` standard coordinate vectors. -/
def coordinateSubspace (r : ℕ) (hr : r ≤ 2 * k + 1) :
    Submodule K (Ambient K k) :=
  span K (Set.range fun i : Fin r ↦ (Pi.basisFun K (Fin (2 * k + 1)))
    (Fin.castLE hr i))

theorem finrank_coordinateSubspace (r : ℕ) (hr : r ≤ 2 * k + 1) :
    finrank K (coordinateSubspace K k r hr) = r := by
  rw [coordinateSubspace, finrank_span_eq_card]
  · simp
  · exact (Pi.basisFun K (Fin (2 * k + 1))).linearIndependent.comp _
      (Fin.castLE_injective hr)

theorem coordinateSubspace_mono {r s : ℕ} (hr : r ≤ 2 * k + 1)
    (hs : s ≤ 2 * k + 1) (hrs : r ≤ s) :
    coordinateSubspace K k r hr ≤ coordinateSubspace K k s hs := by
  apply span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply subset_span
  refine ⟨Fin.castLE hrs i, ?_⟩
  congr 1

/-- The canonical even flag has ranks `2,4,...,2*k`. -/
def coordinateEven : EvenFlag K k where
  subspace i := coordinateSubspace K k (2 * i.val + 2) (by omega)
  monotone_subspace := by
    intro i j hij
    apply coordinateSubspace_mono
    have : i.val ≤ j.val := hij
    omega
  finrank_subspace i := finrank_coordinateSubspace K k _ _

/-- The canonical odd flag has ranks `1,3,...,2*k-1`. -/
def coordinateOdd : OddFlag K k where
  subspace i := coordinateSubspace K k (2 * i.val + 1) (by omega)
  monotone_subspace := by
    intro i j hij
    apply coordinateSubspace_mono
    have : i.val ≤ j.val := hij
    omega
  finrank_subspace i := finrank_coordinateSubspace K k _ _

instance nonemptyEvenFlag : Nonempty (EvenFlag K k) := ⟨coordinateEven K k⟩

instance nonemptyOddFlag : Nonempty (OddFlag K k) := ⟨coordinateOdd K k⟩

theorem compatible_coordinate_flags :
    Compatible K k (coordinateEven K k) (coordinateOdd K k) := by
  constructor
  · intro i
    apply coordinateSubspace_mono
    omega
  · intro i j hij
    apply coordinateSubspace_mono
    have : i.val < j.val := hij
    omega

end UnboundedSSE.Geometry
