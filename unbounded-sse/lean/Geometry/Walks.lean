import Geometry.Flags
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Exact parity lifting and projection

Every walk in the actual folded flag graph lifts to the incidence graph,
starting in either parity, with exactly the same length. Conversely, an
incidence walk projects to a folded walk after stationary steps are removed.
-/

noncomputable section

namespace UnboundedSSE.Geometry

variable (K : Type*) [Field K] (k : ℕ)

abbrev IncidenceVertex := EvenFlag K k ⊕ OddFlag K k

/-- The bipartite graph of interleaving even and odd flags. -/
def incidenceGraph : SimpleGraph (IncidenceVertex K k) where
  Adj x y := match x, y with
    | .inl P, .inr Q => Compatible K k P Q
    | .inr Q, .inl P => Compatible K k P Q
    | _, _ => False
  symm := ⟨by intro x y h; cases x <;> cases y <;> exact h⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

/-- Projection identifies an odd flag with its even polar flag. -/
def projectVertex : IncidenceVertex K k → EvenFlag K k
  | .inl P => P
  | .inr Q => starOdd K k Q

/-- Lift at the even (`false`) or odd (`true`) vertex above a folded vertex. -/
def liftVertex (b : Bool) (P : EvenFlag K k) : IncidenceVertex K k :=
  if b then .inr (starEven K k P) else .inl P

@[simp]
theorem project_lift (b : Bool) (P : EvenFlag K k) :
    projectVertex K k (liftVertex K k b P) = P := by
  cases b <;> simp [liftVertex, projectVertex]

theorem lift_adj {P Q : EvenFlag K k} (h : (foldedGraph K k).Adj P Q) (b : Bool) :
    (incidenceGraph K k).Adj (liftVertex K k b P) (liftVertex K k (!b) Q) := by
  cases b
  · exact h.2
  · exact folded_relation_symmetric K k h.2

/-- Reversing parity once per step. -/
def toggle : ℕ → Bool → Bool
  | 0, b => b
  | n + 1, b => toggle n (!b)

@[simp]
theorem toggle_even (n : ℕ) (b : Bool) : toggle (2 * n) b = b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, show 2 * n + 2 = (2 * n + 1) + 1 by omega]
    simp [toggle, ih]

@[simp]
theorem toggle_odd (n : ℕ) (b : Bool) : toggle (2 * n + 1) b = !b := by
  simp [toggle]

/-- Exact walk lifting, including endpoint parity. -/
theorem folded_walk_lifts {P Q : EvenFlag K k}
    (p : (foldedGraph K k).Walk P Q) (b : Bool) :
    ∃ w : (incidenceGraph K k).Walk
      (liftVertex K k b P) (liftVertex K k (toggle p.length b) Q),
      w.length = p.length := by
  induction p generalizing b with
  | nil => exact ⟨.nil, rfl⟩
  | @cons P R Q h p ih =>
    obtain ⟨w, hw⟩ := ih (!b)
    exact ⟨.cons (lift_adj K k h b) w, congrArg (fun n ↦ n + 1) hw⟩

/-- The two possible projections of an incidence edge differ by a folded
edge, unless they coincide (precisely the deleted-loop case). -/
theorem project_adj_or_eq {x y : IncidenceVertex K k}
    (h : (incidenceGraph K k).Adj x y) :
    projectVertex K k x = projectVertex K k y ∨
      (foldedGraph K k).Adj (projectVertex K k x) (projectVertex K k y) := by
  by_cases heq : projectVertex K k x = projectVertex K k y
  · exact Or.inl heq
  · apply Or.inr
    refine ⟨heq, ?_⟩
    cases x with
    | inl P =>
      cases y with
      | inl R => exact False.elim h
      | inr Q =>
        change Compatible K k P Q at h
        simpa [projectVertex] using h
    | inr Q =>
      cases y with
      | inl P => exact compatible_polarity K k h
      | inr R => exact False.elim h

/-- Incidence walks project after removing stationary steps; length cannot
increase. This statement allows polar incidences that project to loops. -/
theorem incidence_walk_projects {x y : IncidenceVertex K k}
    (p : (incidenceGraph K k).Walk x y) :
    ∃ w : (foldedGraph K k).Walk (projectVertex K k x) (projectVertex K k y),
      w.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil, Nat.le_refl 0⟩
  | @cons x z y h p ih =>
    obtain ⟨w, hw⟩ := ih
    rcases project_adj_or_eq K k h with heq | hadj
    · refine ⟨w.copy heq.symm rfl, ?_⟩
      simpa using Nat.le_succ_of_le hw
    · exact ⟨.cons hadj w, Nat.succ_le_succ hw⟩

/-- A proved incidence route gives a genuine folded-graph metric bound. -/
theorem folded_edist_le_incidence_walk {x y : IncidenceVertex K k}
    (p : (incidenceGraph K k).Walk x y) :
    (foldedGraph K k).edist (projectVertex K k x) (projectVertex K k y) ≤ p.length := by
  obtain ⟨w, hw⟩ := incidence_walk_projects K k p
  exact w.edist_le.trans (by exact_mod_cast hw)

end UnboundedSSE.Geometry
