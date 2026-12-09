import Geometry.WitnessOrbit

noncomputable section

namespace UnboundedSSE.Geometry.WitnessCount

section GeneralAction

variable {G X : Type*} [Group G] [MulAction G X]

/-- Every fiber of an orbit map is a translate of the same stabilizer. -/
def orbitFiberEquivStabilizer (x : X) (a : G) :
    {g : G // g • x = a • x} ≃ MulAction.stabilizer G x where
  toFun g := ⟨a⁻¹ * g.val, by
    change (a⁻¹ * g.val) • x = x
    rw [mul_smul, g.property, inv_smul_smul]⟩
  invFun h := ⟨a * h.val, by
    rw [mul_smul]
    exact congrArg (fun y ↦ a • y) h.property⟩
  left_inv g := by apply Subtype.ext; simp
  right_inv h := by apply Subtype.ext; simp

def orbitPreimageEquivSigma (x : X) (P : X → Prop) :
    {g : G // P (g • x)} ≃
      (Σ y : {y : MulAction.orbit G x // P y.val}, {g : G // g • x = y.val.val}) where
  toFun g := ⟨⟨⟨g.val • x, ⟨g.val,rfl⟩⟩,g.property⟩,⟨g.val,rfl⟩⟩
  invFun y := ⟨y.2.val, by rw [y.2.property]; exact y.1.property⟩
  left_inv g := rfl
  right_inv y := by
    rcases y with ⟨⟨⟨y,hy⟩,hP⟩,⟨g,hg⟩⟩
    cases hg
    rfl

/-- Uniform sampling from a finite group induces uniform sampling on each orbit.
This is an exact integer counting identity, with no probability axiom. -/
theorem card_orbit_preimage [Fintype G] (x : X) (P : X → Prop) :
    Nat.card {g : G // P (g • x)} =
      Nat.card {y : MulAction.orbit G x // P y.val} *
        Nat.card (MulAction.stabilizer G x) := by
  classical
  let : Fintype (MulAction.orbit G x) := (Finite.finite_mulAction_orbit x).fintype
  let : Fintype (MulAction.stabilizer G x) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_congr (orbitPreimageEquivSigma x P), Fintype.card_sigma]
  have hf : ∀ y : {y : MulAction.orbit G x // P y.val},
      Fintype.card {g : G // g • x = y.val.val} =
        Fintype.card (MulAction.stabilizer G x) := by
    intro y
    obtain ⟨a,ha⟩ := y.val.property
    rw [← ha]
    exact Fintype.card_congr (orbitFiberEquivStabilizer x a)
  simp [hf]

end GeneralAction

section GeneralMap

variable {S T : Type*}

def preimageEquivSigma (f : S → T) (P : T → Prop) :
    {s : S // P (f s)} ≃ (Σ t : {t : T // P t}, {s : S // f s = t.val}) where
  toFun s := ⟨⟨f s.val,s.property⟩,⟨s.val,rfl⟩⟩
  invFun t := ⟨t.2.val, by rw [t.2.property]; exact t.1.property⟩
  left_inv s := rfl
  right_inv t := by
    rcases t with ⟨⟨t,hP⟩,⟨s,hs⟩⟩
    cases hs
    rfl

theorem card_preimage_of_uniform_fibers [Fintype S] [Fintype T]
    (f : S → T) (c : ℕ) (hf : ∀ t, Nat.card {s : S // f s = t} = c)
    (P : T → Prop) :
    Nat.card {s : S // P (f s)} = Nat.card {t : T // P t} * c := by
  classical
  simp only [Nat.card_eq_fintype_card] at hf ⊢
  rw [Fintype.card_congr (preimageEquivSigma f P), Fintype.card_sigma]
  simp [hf]

end GeneralMap

end UnboundedSSE.Geometry.WitnessCount
