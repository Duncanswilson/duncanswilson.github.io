import Geometry.Completion
import Geometry.CoordinateFlags
import Geometry.Walks
import Vendor.DegreeDiameter.Lemma21
import Mathlib.Combinatorics.SimpleGraph.Diam

/-! The actual polarity-folded graph is connected and has diameter at most `2*k`.
The common-basis and odd-even sorting proof is imported from the attributed
upstream formalization. The complete-flag bridge and graph projection are proved here. -/

noncomputable section
namespace UnboundedSSE.Geometry
open Module

variable (K : Type*) [Field K] (k : ℕ)

abbrev FullFlag := DegreeDiameter.CompleteFlag K (Ambient K k) (2*k+1)

def fullEven (F : FullFlag K k) : EvenFlag K k where
  subspace i := F ⟨2*i.val+2, by omega⟩
  monotone_subspace := by
    intro i j hij
    apply F.strictMono_space.monotone
    change 2*i.val+2 ≤ 2*j.val+2
    have : i.val ≤ j.val := hij
    omega
  finrank_subspace i := F.finrank_space _

def fullOdd (F : FullFlag K k) : OddFlag K k where
  subspace i := F ⟨2*i.val+1, by omega⟩
  monotone_subspace := by
    intro i j hij
    apply F.strictMono_space.monotone
    change 2*i.val+1 ≤ 2*j.val+1
    have : i.val ≤ j.val := hij
    omega
  finrank_subspace i := F.finrank_space _

theorem compatible_full_parts (F : FullFlag K k) :
    Compatible K k (fullEven K k F) (fullOdd K k F) := by
  constructor
  · intro i
    apply F.strictMono_space.monotone
    change 2*i.val+1 ≤ 2*i.val+2
    omega
  · intro i j hij
    apply F.strictMono_space.monotone
    change 2*i.val+2 ≤ 2*j.val+1
    have : i.val < j.val := hij
    omega

@[simp] theorem fullEven_completeEven (P : EvenFlag K k) :
    fullEven K k (completeEven K k P) = P := by
  apply HalfFlag.ext K k
  intro i
  exact completeEven_even K k P i

theorem fullEven_eq_of_step {s : Fin (2*k+1)} {F H : FullFlag K k}
    (h : DegreeDiameter.AlternatingStep K (Ambient K k) s F H)
    (hs : (s.val+1)%2 = 1) : fullEven K k F = fullEven K k H := by
  apply HalfFlag.ext K k
  intro i
  apply h
  simp only [hs]
  omega

theorem fullOdd_eq_of_step {s : Fin (2*k+1)} {F H : FullFlag K k}
    (h : DegreeDiameter.AlternatingStep K (Ambient K k) s F H)
    (hs : (s.val+1)%2 = 0) : fullOdd K k F = fullOdd K k H := by
  apply HalfFlag.ext K k
  intro i
  apply h
  simp only [hs]
  omega

theorem folded_edist_le_two_of_parts (F₀ F₁ F₂ : FullFlag K k)
    (heven : fullEven K k F₀ = fullEven K k F₁)
    (hodd : fullOdd K k F₁ = fullOdd K k F₂) :
    (foldedGraph K k).edist (fullEven K k F₀) (fullEven K k F₂) ≤ 2 := by
  have hleft : (incidenceGraph K k).Adj (.inl (fullEven K k F₀))
      (.inr (fullOdd K k F₁)) := by
    change Compatible K k _ _
    rw [heven]
    exact compatible_full_parts K k F₁
  have hright : (incidenceGraph K k).Adj (.inr (fullOdd K k F₁))
      (.inl (fullEven K k F₂)) := by
    change Compatible K k _ _
    rw [hodd]
    exact compatible_full_parts K k F₂
  let p := SimpleGraph.Walk.cons hleft (.cons hright .nil)
  simpa [p, projectVertex] using folded_edist_le_incidence_walk K k p

theorem edist_chain_le_two {W : Type*} (G : SimpleGraph W) (P : ℕ → W) :
    ∀ m : ℕ, (∀ j < m, G.edist (P j) (P (j+1)) ≤ 2) →
      G.edist (P 0) (P m) ≤ (2*m : ℕ) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro h
    calc
      G.edist (P 0) (P (m+1)) ≤ G.edist (P 0) (P m) + G.edist (P m) (P (m+1)) :=
        G.edist_triangle
      _ ≤ (2*m : ℕ) + (2 : ℕ∞) :=
        add_le_add (ih fun j hj ↦ h j (by omega)) (h m (by omega))
      _ = (2*(m+1) : ℕ) := by push_cast; ring

/-- Uniform metric bound for the actual graph, with no counting hypotheses. -/
theorem foldedGraph_edist_le (P Q : EvenFlag K k) :
    (foldedGraph K k).edist P Q ≤ (2*k : ℕ) := by
  let F := completeEven K k P
  let H := completeEven K k Q
  obtain ⟨route, hzero, hlast, hstep⟩ :=
    DegreeDiameter.alternating_route K (Ambient K k) F H
  let E : ℕ → EvenFlag K k := fun j ↦
    if hj : j ≤ k then fullEven K k (route ⟨2*j, by omega⟩) else P
  have hchain : ∀ j < k, (foldedGraph K k).edist (E j) (E (j+1)) ≤ 2 := by
    intro j hj
    let sOdd : Fin (2*k+1) := ⟨2*j, by omega⟩
    let sEven : Fin (2*k+1) := ⟨2*j+1, by omega⟩
    have heven := fullEven_eq_of_step K k (hstep sOdd) (by simp [sOdd])
    have hodd := fullOdd_eq_of_step K k (hstep sEven) (by simp [sEven]; omega)
    have hd := folded_edist_le_two_of_parts K k
      (route sOdd.castSucc) (route sOdd.succ) (route sEven.succ) heven (by
        simpa [sOdd, sEven] using hodd)
    have hs : sOdd.castSucc = ⟨2*j, by omega⟩ := by
      apply Fin.ext
      simp [sOdd]
    have he : sEven.succ = ⟨2*(j+1), by omega⟩ := by
      apply Fin.ext
      simp [sEven]
      omega
    rw [hs, he] at hd
    simpa [E, show j ≤ k by omega, show j+1 ≤ k by omega] using hd
  have hEzero : E 0 = P := by simp [E, hzero, F]
  have hlastPart : fullEven K k (route ⟨2*k, by omega⟩) = fullEven K k H := by
    let s : Fin (2*k+1) := Fin.last (2*k)
    have h := fullEven_eq_of_step K k (hstep s) (by simp [s])
    have hs : s.castSucc = ⟨2*k, by omega⟩ := by apply Fin.ext; simp [s]
    have he : s.succ = Fin.last (2*k+1) := by apply Fin.ext; simp [s]
    rw [hs, he, hlast] at h
    exact h
  have hElast : E k = Q := by simp [E, hlastPart, H]
  simpa [hEzero, hElast] using edist_chain_le_two (foldedGraph K k) E k hchain

theorem foldedGraph_ediam_le : (foldedGraph K k).ediam ≤ (2*k : ℕ) :=
  SimpleGraph.ediam_le_of_edist_le (foldedGraph_edist_le K k)

theorem foldedGraph_connected : (foldedGraph K k).Connected := by
  apply SimpleGraph.connected_of_ediam_ne_top
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top (2*k)) (foldedGraph_ediam_le K k)

theorem foldedGraph_dist_le (P Q : EvenFlag K k) :
    (foldedGraph K k).dist P Q ≤ 2*k := by
  have h := foldedGraph_edist_le K k P Q
  exact ENat.toNat_le_of_le_natCast h

theorem foldedGraph_diam_le : (foldedGraph K k).diam ≤ 2*k := by
  unfold SimpleGraph.diam
  exact ENat.toNat_le_of_le_natCast (foldedGraph_ediam_le K k)

/-- Two consecutive alternating layers give an actual two-edge incidence walk. -/
def full_two_step_walk (F₀ F₁ F₂ : FullFlag K k)
    (heven : fullEven K k F₀ = fullEven K k F₁)
    (hodd : fullOdd K k F₁ = fullOdd K k F₂) :
    (incidenceGraph K k).Walk (.inl (fullEven K k F₀)) (.inl (fullEven K k F₂)) := by
  have hl : (incidenceGraph K k).Adj (.inl (fullEven K k F₀))
      (.inr (fullOdd K k F₁)) := by
    change Compatible K k _ _
    rw [heven]
    exact compatible_full_parts K k F₁
  have hr : (incidenceGraph K k).Adj (.inr (fullOdd K k F₁))
      (.inl (fullEven K k F₂)) := by
    change Compatible K k _ _
    rw [hodd]
    exact compatible_full_parts K k F₂
  exact .cons hl (.cons hr .nil)

@[simp] theorem full_two_step_walk_length (F₀ F₁ F₂ : FullFlag K k)
    (heven : fullEven K k F₀ = fullEven K k F₁)
    (hodd : fullOdd K k F₁ = fullOdd K k F₂) :
    (full_two_step_walk K k F₀ F₁ F₂ heven hodd).length = 2 := rfl

theorem exists_walk_chain_two {W : Type*} (G : SimpleGraph W) (P : ℕ → W) :
    ∀ m : ℕ, (∀ j < m, ∃ p : G.Walk (P j) (P (j+1)), p.length = 2) →
      ∃ p : G.Walk (P 0) (P m), p.length = 2*m := by
  intro m
  induction m with
  | zero => exact fun _ ↦ ⟨.nil, rfl⟩
  | succ m ih =>
    intro h
    obtain ⟨p, hp⟩ := ih (fun j hj ↦ h j (by omega))
    obtain ⟨q, hq⟩ := h m (by omega)
    exact ⟨p.append q, by simp [hp, hq]; omega⟩

/-- Exact `2*k`-step incidence routing between arbitrary even flags. -/
theorem incidence_even_route (P Q : EvenFlag K k) :
    ∃ p : (incidenceGraph K k).Walk (.inl P) (.inl Q), p.length = 2*k := by
  let F := completeEven K k P
  let H := completeEven K k Q
  obtain ⟨route, hzero, hlast, hstep⟩ :=
    DegreeDiameter.alternating_route K (Ambient K k) F H
  let E : ℕ → EvenFlag K k := fun j ↦
    if hj : j ≤ k then fullEven K k (route ⟨2*j, by omega⟩) else P
  have hchain : ∀ j < k,
      ∃ p : (incidenceGraph K k).Walk (.inl (E j)) (.inl (E (j+1))), p.length = 2 := by
    intro j hj
    let sOdd : Fin (2*k+1) := ⟨2*j, by omega⟩
    let sEven : Fin (2*k+1) := ⟨2*j+1, by omega⟩
    have heven := fullEven_eq_of_step K k (hstep sOdd) (by simp [sOdd])
    have hodd := fullOdd_eq_of_step K k (hstep sEven) (by simp [sEven]; omega)
    let p := full_two_step_walk K k
      (route sOdd.castSucc) (route sOdd.succ) (route sEven.succ) heven (by
        simpa [sOdd, sEven] using hodd)
    have hs : sOdd.castSucc = ⟨2*j, by omega⟩ := by apply Fin.ext; simp [sOdd]
    have he : sEven.succ = ⟨2*(j+1), by omega⟩ := by
      apply Fin.ext
      simp [sEven]
      omega
    have he0 : fullEven K k (route sOdd.castSucc) = E j := by
      rw [hs]
      simp [E, show j ≤ k by omega]
    have he1 : fullEven K k (route sEven.succ) = E (j+1) := by
      rw [he]
      simp [E, show j+1 ≤ k by omega]
    refine ⟨p.copy (congrArg Sum.inl he0) (congrArg Sum.inl he1), ?_⟩
    simp [p]
  have hEzero : E 0 = P := by simp [E, hzero, F]
  have hlastPart : fullEven K k (route ⟨2*k, by omega⟩) = fullEven K k H := by
    let s : Fin (2*k+1) := Fin.last (2*k)
    have h := fullEven_eq_of_step K k (hstep s) (by simp [s])
    have hs : s.castSucc = ⟨2*k, by omega⟩ := by apply Fin.ext; simp [s]
    have he : s.succ = Fin.last (2*k+1) := by apply Fin.ext; simp [s]
    rw [hs, he, hlast] at h
    exact h
  have hElast : E k = Q := by simp [E, hlastPart, H]
  obtain ⟨p, hp⟩ :=
    exists_walk_chain_two (incidenceGraph K k) (fun j ↦ .inl (E j)) k hchain
  exact ⟨p.copy (congrArg Sum.inl hEzero) (congrArg Sum.inl hElast), by simpa using hp⟩

end UnboundedSSE.Geometry

#print axioms UnboundedSSE.Geometry.foldedGraph_connected
#print axioms UnboundedSSE.Geometry.foldedGraph_diam_le
#print axioms UnboundedSSE.Geometry.incidence_even_route
