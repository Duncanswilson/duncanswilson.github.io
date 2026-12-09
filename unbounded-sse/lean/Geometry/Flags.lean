import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic

/-!
# Actual finite-coordinate flag construction and polarity

This file defines the graph in Section 1 of `unbounded.pdf`, using subspaces
of `K^(2*k+1)`. The orthogonal-complement involution is proved for the ordinary
dot product over every field, including characteristic two. No graph-family
existence, separation estimate, diameter, or equilibrium property is assumed.

The counting and witness lemmas of the paper are not proved by this file.
-/

noncomputable section

namespace UnboundedSSE.Geometry

open Module

variable (K : Type*) [Field K] (k : ℕ)

abbrev Ambient := Fin (2 * k + 1) → K

/-- Rank `2*i+ε`, with `ε=1` for odd and `ε=2` for even flags. -/
structure HalfFlag (ε : ℕ) where
  subspace : Fin k → Submodule K (Ambient K k)
  monotone_subspace : Monotone subspace
  finrank_subspace : ∀ i, finrank K (subspace i) = 2 * i.val + ε

abbrev EvenFlag := HalfFlag K k 2
abbrev OddFlag := HalfFlag K k 1

@[ext]
theorem HalfFlag.ext {ε : ℕ} {P Q : HalfFlag K k ε}
    (h : ∀ i, P.subspace i = Q.subspace i) : P = Q := by
  cases P
  cases Q
  simp_all only [mk.injEq]
  exact funext h

instance finiteHalfFlag [Finite K] (ε : ℕ) : Finite (HalfFlag K k ε) := by
  let : Finite (Submodule K (Ambient K k)) :=
    Finite.of_injective (fun S : Submodule K (Ambient K k) ↦ (S : Set (Ambient K k)))
      SetLike.coe_injective
  exact Finite.of_injective HalfFlag.subspace (fun _ _ h ↦ HalfFlag.ext K k (congrFun h))

/-- The standard bilinear dot product; no positivity is needed. -/
def dotForm : LinearMap.BilinForm K (Ambient K k) := dotProductBilin K K

theorem dotForm_symmetric : (dotForm K k).IsSymm := by
  constructor
  intro x y
  exact dotProduct_comm x y

theorem dotForm_nondegenerate : (dotForm K k).Nondegenerate := by
  constructor
  · intro x hx
    funext i
    have hi := hx (Pi.single i 1)
    simpa [dotForm, dotProductBilin, dotProduct_single] using hi
  · intro y hy
    funext i
    have hi := hy (Pi.single i 1)
    simpa [dotForm, dotProductBilin, single_dotProduct] using hi

/-- Orthogonal complement with respect to the standard dot product. -/
def perp (W : Submodule K (Ambient K k)) : Submodule K (Ambient K k) :=
  (dotForm K k).orthogonal W

theorem perp_antitone : Antitone (perp K k) := by
  intro U W h
  exact LinearMap.BilinForm.orthogonal_le h

@[simp]
theorem perp_perp (W : Submodule K (Ambient K k)) : perp K k (perp K k W) = W :=
  LinearMap.BilinForm.orthogonal_orthogonal
    (dotForm_nondegenerate K k) (dotForm_symmetric K k).isRefl W

theorem finrank_perp (W : Submodule K (Ambient K k)) :
    finrank K (perp K k W) = 2 * k + 1 - finrank K W := by
  rw [perp, LinearMap.BilinForm.finrank_orthogonal (dotForm_nondegenerate K k)]
  simp [Ambient]

/-- Reverse an even flag and take orthogonal complements. -/
def starEven (P : EvenFlag K k) : OddFlag K k where
  subspace i := perp K k (P.subspace i.rev)
  monotone_subspace := by
    intro i j hij
    apply perp_antitone K k
    exact P.monotone_subspace (Fin.rev_le_rev.mpr hij)
  finrank_subspace := by
    intro i
    rw [finrank_perp, P.finrank_subspace]
    simp only [Fin.val_rev]
    have := i.isLt
    omega

/-- Reverse an odd flag and take orthogonal complements. -/
def starOdd (Q : OddFlag K k) : EvenFlag K k where
  subspace i := perp K k (Q.subspace i.rev)
  monotone_subspace := by
    intro i j hij
    apply perp_antitone K k
    exact Q.monotone_subspace (Fin.rev_le_rev.mpr hij)
  finrank_subspace := by
    intro i
    rw [finrank_perp, Q.finrank_subspace]
    simp only [Fin.val_rev]
    have := i.isLt
    omega

@[simp]
theorem starOdd_starEven (P : EvenFlag K k) : starOdd K k (starEven K k P) = P := by
  ext i
  simp [starOdd, starEven]

@[simp]
theorem starEven_starOdd (Q : OddFlag K k) : starEven K k (starOdd K k Q) = Q := by
  ext i
  simp [starOdd, starEven]

/-- The actual polarity bijection between the two finite flag classes. -/
def polarity : EvenFlag K k ≃ OddFlag K k where
  toFun := starEven K k
  invFun := starOdd K k
  left_inv := starOdd_starEven K k
  right_inv := starEven_starOdd K k

/-- Interleaving: odd rank `2*i+1` lies below even rank `2*i+2`,
and each earlier even rank lies below each later odd rank. -/
def Compatible (P : EvenFlag K k) (Q : OddFlag K k) : Prop :=
  (∀ i, Q.subspace i ≤ P.subspace i) ∧
  (∀ i j, i < j → P.subspace i ≤ Q.subspace j)

theorem compatible_polarity {P : EvenFlag K k} {Q : OddFlag K k}
    (h : Compatible K k P Q) :
    Compatible K k (starOdd K k Q) (starEven K k P) := by
  constructor
  · intro i
    exact perp_antitone K k (h.1 i.rev)
  · intro i j hij
    exact perp_antitone K k (h.2 j.rev i.rev (Fin.rev_lt_rev.mpr hij))

theorem compatible_polarity_iff (P : EvenFlag K k) (Q : OddFlag K k) :
    Compatible K k (starOdd K k Q) (starEven K k P) ↔ Compatible K k P Q := by
  constructor
  · intro h
    simpa using compatible_polarity K k h
  · exact compatible_polarity K k

theorem folded_relation_symmetric {P Q : EvenFlag K k}
    (h : Compatible K k P (starEven K k Q)) :
    Compatible K k Q (starEven K k P) := by
  simpa using compatible_polarity K k h

/-- The graph proposed in `unbounded.pdf`: compatibility with the polar flag,
with loops deleted. This is an actual graph, not an assumed family. -/
def foldedGraph : SimpleGraph (EvenFlag K k) where
  Adj P Q := P ≠ Q ∧ Compatible K k P (starEven K k Q)
  symm := by
    constructor
    intro P Q h
    exact ⟨h.1.symm, folded_relation_symmetric K k h.2⟩
  loopless := ⟨fun P h ↦ h.1 rfl⟩

@[simp]
theorem foldedGraph_adj_iff (P Q : EvenFlag K k) :
    (foldedGraph K k).Adj P Q ↔ P ≠ Q ∧ Compatible K k P (starEven K k Q) := Iff.rfl

end UnboundedSSE.Geometry
