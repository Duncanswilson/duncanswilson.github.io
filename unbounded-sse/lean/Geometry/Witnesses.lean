import Geometry.CoordinateFlags
import Geometry.Intersection
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Witness flags and the prescribed neighboring flag

The witness construction is expressed in an arbitrary basis. A triangular
change of an adapted basis has the same prefix subspaces, so this formulation
isolates the linear-algebra content from the subsequent orbit count.
-/

noncomputable section

namespace UnboundedSSE.Geometry

open Module Submodule

variable (K : Type*) [Field K] (k : ℕ)

/-- The subspace spanned by a specified subset of a basis. -/
def basisSpan (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (s : Set (Fin (2*k+1))) : Submodule K (Ambient K k) :=
  span K (b '' s)

theorem basisSpan_mono (b : Basis (Fin (2*k+1)) K (Ambient K k))
    {s t : Set (Fin (2*k+1))} (hst : s ⊆ t) :
    basisSpan K k b s ≤ basisSpan K k b t :=
  span_mono (Set.image_mono hst)

theorem basisSpan_inf (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (s t : Set (Fin (2*k+1))) :
    basisSpan K k b s ⊓ basisSpan K k b t = basisSpan K k b (s ∩ t) := by
  ext x
  simp only [basisSpan, mem_inf, b.mem_span_image]
  exact (Set.subset_inter_iff).symm

theorem basisSpan_map (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (e : Ambient K k ≃ₗ[K] Ambient K k) (s : Set (Fin (2*k+1))) :
    (basisSpan K k b s).map e.toLinearMap = basisSpan K k (b.map e) s := by
  simp only [basisSpan, map_span, Set.image_image, Basis.coe_map,
    LinearEquiv.coe_coe]
  rfl

@[simp] theorem basis_mem_basisSpan (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (s : Set (Fin (2*k+1))) (j : Fin (2*k+1)) :
    b j ∈ basisSpan K k b s ↔ j ∈ s := b.self_mem_span_image

theorem basisSpan_injective (b : Basis (Fin (2*k+1)) K (Ambient K k)) :
    Function.Injective (basisSpan K k b) := by
  intro s t h
  ext j
  rw [← basis_mem_basisSpan K k b s j, ← basis_mem_basisSpan K k b t j, h]

/-- Prefix subspaces of a basis, including ranks zero and the ambient rank. -/
def basisPrefix (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (r : ℕ) : Submodule K (Ambient K k) := basisSpan K k b {j | j.val < r}

theorem basisPrefix_mono (b : Basis (Fin (2*k+1)) K (Ambient K k))
    {r s : ℕ} (h : r ≤ s) : basisPrefix K k b r ≤ basisPrefix K k b s :=
  basisSpan_mono K k b (fun _ hj ↦ lt_of_lt_of_le hj h)

theorem basisPrefix_eq_range (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (r : ℕ) (hr : r ≤ 2*k+1) :
    basisPrefix K k b r = span K (Set.range fun j : Fin r ↦ b (Fin.castLE hr j)) := by
  unfold basisPrefix basisSpan
  congr 1
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j.val, hj⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.castLE hr j, j.isLt, rfl⟩

theorem finrank_basisPrefix (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (r : ℕ) (hr : r ≤ 2*k+1) : finrank K (basisPrefix K k b r) = r := by
  rw [basisPrefix_eq_range K k b r hr, finrank_span_eq_card]
  · simp
  · exact b.linearIndependent.comp _ (Fin.castLE_injective hr)

def basisEven (b : Basis (Fin (2*k+1)) K (Ambient K k)) : EvenFlag K k where
  subspace i := basisPrefix K k b (2*i.val+2)
  monotone_subspace := by
    intro i j hij
    apply basisPrefix_mono
    have : i.val ≤ j.val := hij
    omega
  finrank_subspace i := finrank_basisPrefix K k b _ (by omega)

def basisOdd (b : Basis (Fin (2*k+1)) K (Ambient K k)) : OddFlag K k where
  subspace i := basisPrefix K k b (2*i.val+1)
  monotone_subspace := by
    intro i j hij
    apply basisPrefix_mono
    have : i.val ≤ j.val := hij
    omega
  finrank_subspace i := finrank_basisPrefix K k b _ (by omega)

theorem compatible_basis_flags (b : Basis (Fin (2*k+1)) K (Ambient K k)) :
    Compatible K k (basisEven K k b) (basisOdd K k b) := by
  constructor
  · intro i
    apply basisPrefix_mono
    omega
  · intro i j hij
    apply basisPrefix_mono
    have : i.val < j.val := hij
    omega

/-- Zero-based anchor of the witness subspace of rank `2*i+2`. -/
def witnessAnchor (i : Fin k) : Fin (2*k+1) := ⟨2*i.rev.val, by have := i.rev.isLt; omega⟩

/-- Basis indices occurring in a witness subspace. -/
def witnessIndexSet (i : Fin k) : Set (Fin (2*k+1)) :=
  {j | j.val = 2*i.rev.val ∨ 2*i.rev.val+2 ≤ j.val}

/-- An explicit enumeration, omitting the index immediately after the anchor. -/
def witnessIndex (i : Fin k) (j : Fin (2*i.val+2)) : Fin (2*k+1) :=
  ⟨if j.val = 0 then 2*i.rev.val else 2*i.rev.val+j.val+1, by
    have hi := i.isLt
    have hj := j.isLt
    simp only [Fin.val_rev]
    split_ifs <;> omega⟩

theorem witnessIndex_injective (i : Fin k) : Function.Injective (witnessIndex k i) := by
  intro j l h
  apply Fin.ext
  have hval := congrArg Fin.val h
  simp only [witnessIndex] at hval
  split_ifs at hval <;> omega

theorem range_witnessIndex (i : Fin k) : Set.range (witnessIndex k i) = witnessIndexSet k i := by
  ext j
  constructor
  · rintro ⟨l, rfl⟩
    simp only [witnessIndexSet, Set.mem_ofPred_eq, witnessIndex]
    split_ifs <;> omega
  · intro hj
    rcases hj with hj | hj
    · refine ⟨⟨0, by omega⟩, ?_⟩
      apply Fin.ext
      simpa [witnessIndex] using hj.symm
    · refine ⟨⟨j.val-(2*i.rev.val+1), ?_⟩, ?_⟩
      · have hi := i.isLt
        have hjt := j.isLt
        simp only [Fin.val_rev] at *
        omega
      · apply Fin.ext
        simp only [witnessIndex]
        split_ifs <;> omega

theorem witnessIndexSet_mono : Monotone (witnessIndexSet k) := by
  intro i j hij x hx
  have hval : i.val ≤ j.val := hij
  simp only [witnessIndexSet, Set.mem_ofPred_eq, Fin.val_rev] at *
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- The even witness flag associated to a basis. -/
def witnessFlag (b : Basis (Fin (2*k+1)) K (Ambient K k)) : EvenFlag K k where
  subspace i := basisSpan K k b (witnessIndexSet k i)
  monotone_subspace := by
    intro i j hij
    exact basisSpan_mono K k b (witnessIndexSet_mono k hij)
  finrank_subspace := by
    intro i
    rw [basisSpan, ← range_witnessIndex]
    rw [← Set.range_comp]
    rw [finrank_span_eq_card]
    · simp
    · exact b.linearIndependent.comp _ (witnessIndex_injective k i)

@[simp] theorem basisPrefix_zero (b : Basis (Fin (2*k+1)) K (Ambient K k)) :
    basisPrefix K k b 0 = ⊥ := by simp [basisPrefix, basisSpan]

theorem basisPrefix_succ (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (r : Fin (2*k+1)) :
    basisPrefix K k b (r.val+1) = basisPrefix K k b r.val ⊔ K ∙ b r := by
  have hset : {j : Fin (2*k+1) | j.val < r.val+1} =
      {j : Fin (2*k+1) | j.val < r.val} ∪ {r} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Fin.ext_iff]
    omega
  unfold basisPrefix basisSpan
  rw [hset, Set.image_union, span_union, Set.image_singleton]

/-- The witness meets the upper bounding subspace in exactly its anchor line. -/
theorem witnessFlag_inf_prefix (b : Basis (Fin (2*k+1)) K (Ambient K k))
    (i : Fin k) :
    (witnessFlag K k b).subspace i ⊓ basisPrefix K k b (2*i.rev.val+2) =
      K ∙ b (witnessAnchor k i) := by
  change basisSpan K k b (witnessIndexSet k i) ⊓
    basisSpan K k b {j | j.val < 2*i.rev.val+2} = _
  rw [basisSpan_inf]
  have hset : witnessIndexSet k i ∩ {j | j.val < 2*i.rev.val+2} =
      {witnessAnchor k i} := by
    ext j
    simp only [witnessIndexSet, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, Fin.ext_iff, witnessAnchor]
    omega
  rw [hset]
  simp only [basisSpan, Set.image_singleton]

/-- Any subspace below the upper bounding prefix which meets the witness
nontrivially must contain the anchor vector. -/
theorem anchor_mem_of_witness_inf_ne_bot
    (b : Basis (Fin (2*k+1)) K (Ambient K k)) (i : Fin k)
    (Z : Submodule K (Ambient K k))
    (hZ : Z ≤ basisPrefix K k b (2*i.rev.val+2))
    (hne : Z ⊓ (witnessFlag K k b).subspace i ≠ ⊥) :
    b (witnessAnchor k i) ∈ Z := by
  by_contra hnot
  have hdis : Disjoint Z (K ∙ b (witnessAnchor k i)) :=
    disjoint_span_singleton_of_notMem hnot
  have hline : Z ⊓ (witnessFlag K k b).subspace i ≤ K ∙ b (witnessAnchor k i) := by
    calc
      Z ⊓ (witnessFlag K k b).subspace i ≤
          basisPrefix K k b (2*i.rev.val+2) ⊓ (witnessFlag K k b).subspace i :=
        inf_le_inf_right _ hZ
      _ = K ∙ b (witnessAnchor k i) := by
        rw [inf_comm, witnessFlag_inf_prefix]
  apply hne
  apply le_bot_iff.mp
  calc
    Z ⊓ (witnessFlag K k b).subspace i ≤ Z ⊓ K ∙ b (witnessAnchor k i) :=
      le_inf inf_le_left hline
    _ = ⊥ := hdis.eq_bot

/-- The intersection tests single out exactly the odd flag belonging to the
basis, among all odd flags interleaving with its even flag. -/
theorem odd_neighbor_unique_of_witness_intersections
    (b : Basis (Fin (2*k+1)) K (Ambient K k)) (z : OddFlag K k)
    (hz : Compatible K k (basisEven K k b) z)
    (hint : ∀ i, z.subspace i ⊓ (witnessFlag K k b).subspace i.rev ≠ ⊥) :
    z = basisOdd K k b := by
  apply HalfFlag.ext K k
  intro i
  have hupper : z.subspace i ≤ basisPrefix K k b (2*i.rev.rev.val+2) := by
    simpa only [Fin.rev_rev, basisEven] using hz.1 i
  have hanchor := anchor_mem_of_witness_inf_ne_bot K k b i.rev (z.subspace i)
    hupper (hint i)
  have hlower : basisPrefix K k b (2*i.val) ≤ z.subspace i := by
    by_cases hi : i.val = 0
    · simp [hi]
    · let j : Fin k := ⟨i.val-1, by have := i.isLt; omega⟩
      have hji : j < i := by change j.val < i.val; dsimp [j]; omega
      have heq : 2*j.val+2 = 2*i.val := by dsimp [j]; omega
      simpa only [basisEven, heq] using hz.2 j i hji
  let a : Fin (2*k+1) := ⟨2*i.val, by have := i.isLt; omega⟩
  have ha : witnessAnchor k i.rev = a := by
    apply Fin.ext
    simp only [witnessAnchor, Fin.rev_rev, a]
  have hsub : basisPrefix K k b (2*i.val+1) ≤ z.subspace i := by
    have heq := basisPrefix_succ K k b a
    change basisPrefix K k b (a.val+1) ≤ z.subspace i
    rw [heq]
    apply sup_le hlower
    apply span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact hx ▸ (ha ▸ hanchor)
  symm
  apply Submodule.eq_of_le_of_finrank_eq hsub
  rw [finrank_basisPrefix K k b _ (by have := i.isLt; omega), z.finrank_subspace]

/-- A short walk to this witness from an odd neighbor identifies that neighbor
uniquely. This applies the proved geometric intersection lemma. -/
theorem odd_neighbor_unique_of_short_walk
    (b : Basis (Fin (2*k+1)) K (Ambient K k)) (z : OddFlag K k)
    (hz : Compatible K k (basisEven K k b) z)
    (p : (incidenceGraph K k).Walk (.inr z) (.inl (witnessFlag K k b)))
    (hl : p.length ≤ 2*k-1) : z = basisOdd K k b := by
  apply odd_neighbor_unique_of_witness_intersections K k b z hz
  exact fun i ↦ short_odd_even_walk_intersection K k p hl i

/-- An explicit second odd neighbor, changing the first line to the second
basis vector while leaving all higher odd ranks fixed. -/
def alternateOdd (b : Basis (Fin (2*k+1)) K (Ambient K k)) (hk : 1 ≤ k) :
    OddFlag K k where
  subspace i := if i.val = 0 then K ∙ b ⟨1, by omega⟩
    else basisPrefix K k b (2*i.val+1)
  monotone_subspace := by
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    by_cases hj : j.val = 0
    · have hi : i.val = 0 := by omega
      simp only [hj, hi, ↓reduceIte, le_refl]
    · simp only [hj, ↓reduceIte]
      split_ifs with hi
      · apply span_le.mpr
        rintro x rfl
        apply (basis_mem_basisSpan K k b _ _).2
        change 1 < 2*j.val+1
        omega
      · apply basisPrefix_mono
        omega
  finrank_subspace := by
    intro i
    change finrank K ↥(if i.val = 0 then K ∙ b ⟨1, by omega⟩
      else basisPrefix K k b (2*i.val+1) : Submodule K (Ambient K k)) = 2*i.val+1
    by_cases hi : i.val = 0
    · rw [if_pos hi, finrank_span_singleton (b.ne_zero _)]
      omega
    · rw [if_neg hi]
      exact finrank_basisPrefix K k b _ (by have := i.isLt; omega)

theorem compatible_alternateOdd
    (b : Basis (Fin (2*k+1)) K (Ambient K k)) (hk : 1 ≤ k) :
    Compatible K k (basisEven K k b) (alternateOdd K k b hk) := by
  constructor
  · intro i
    change (if i.val = 0 then K ∙ b ⟨1, by omega⟩
      else basisPrefix K k b (2*i.val+1)) ≤ basisPrefix K k b (2*i.val+2)
    split_ifs with hi
    · apply span_le.mpr
      rintro x rfl
      apply (basis_mem_basisSpan K k b _ _).2
      change 1 < 2*i.val+2
      omega
    · apply basisPrefix_mono
      omega
  · intro i j hij
    have hij' : i.val < j.val := hij
    have hj : j.val ≠ 0 := by omega
    change basisPrefix K k b (2*i.val+2) ≤ _
    simp only [alternateOdd, hj, ↓reduceIte]
    apply basisPrefix_mono
    omega

theorem alternateOdd_ne_basisOdd
    (b : Basis (Fin (2*k+1)) K (Ambient K k)) (hk : 1 ≤ k) :
    alternateOdd K k b hk ≠ basisOdd K k b := by
  intro h
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin (2*k+1) := ⟨1, by omega⟩
  have hm : b j ∈ (alternateOdd K k b hk).subspace i := by
    change b j ∈ if i.val = 0 then K ∙ b ⟨1, by omega⟩
      else basisPrefix K k b (2*i.val+1)
    simp only [i, ↓reduceIte]
    exact mem_span_singleton_self _
  rw [h] at hm
  change b j ∈ basisSpan K k b {j | j.val < 2*i.val+1} at hm
  rw [basis_mem_basisSpan] at hm
  change 1 < 1 at hm
  omega

theorem exists_other_odd_neighbor
    (b : Basis (Fin (2*k+1)) K (Ambient K k)) (hk : 1 ≤ k) :
    ∃ z : OddFlag K k, Compatible K k (basisEven K k b) z ∧ z ≠ basisOdd K k b :=
  ⟨alternateOdd K k b hk, compatible_alternateOdd K k b hk,
    alternateOdd_ne_basisOdd K k b hk⟩

#print axioms odd_neighbor_unique_of_short_walk
#print axioms exists_other_odd_neighbor

end UnboundedSSE.Geometry
