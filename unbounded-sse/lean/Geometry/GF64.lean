import Geometry.CoordinateFlags
import Geometry.Walks
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The concrete field of order 64

This instantiates the paper's family over an actual field of order64.
Finiteness, nonemptiness, and the polarity are proved here. Connectedness,
diameter `2*k`, strict sum-swap equilibrium, and the sharp asymptotic are
proved in the downstream modules and assembled in `Main.lean`.
-/

noncomputable section

namespace UnboundedSSE.Geometry

/-- The degree-six extension of the field with two elements. -/
abbrev GF64 := GaloisField 2 6

theorem GF64_card : Nat.card GF64 = 64 := by
  simpa using GaloisField.card 2 6 (by decide : 6 ≠ 0)

theorem GF64_characteristic_two : CharP GF64 2 := inferInstance

/-- The actual proposed finite simple graph for every parameter `k`. -/
def graph64 (k : ℕ) : SimpleGraph (EvenFlag GF64 k) := foldedGraph GF64 k

theorem graph64_vertices_finite (k : ℕ) : Finite (EvenFlag GF64 k) := inferInstance

theorem graph64_vertices_nonempty (k : ℕ) : Nonempty (EvenFlag GF64 k) := inferInstance

/-- A concrete field in characteristic two still has the needed nondegenerate
dot-product polarity. This does not assume anisotropy of the dot product. -/
theorem graph64_polarity_involution (k : ℕ) (P : EvenFlag GF64 k) :
    starOdd GF64 k (starEven GF64 k P) = P := starOdd_starEven GF64 k P

end UnboundedSSE.Geometry
