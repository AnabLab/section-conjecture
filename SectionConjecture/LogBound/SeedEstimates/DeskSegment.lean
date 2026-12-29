import SectionConjecture.LogBound.SeedEstimates.PassiveDisk

/-!
# Simultaneous passive displacement of a desk mark and a detector

Trmark 194–212. The expansion point can be displaced from the centre
of the local inverse. Both paths start there and follow the same
affine segment, with the reading of the mark prescribed throughout.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport Metric
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- Lift the same segment into two domains of definition. The first
path records the detector coordinates for the comparison with the
Taylor path. The second retains the specified desk mark. -/
theorem desk_segment {g : ℕ} {A : Type} [CommRing A] {D : Hall}
    {ε η : ℝ} (x : (Fin g → ℂ) → A →+* ℂ)
    (cont : ∀ a, ContinuousOn (fun v => x v a) (closedBall 0 ε))
    (y : C(↥(closedBall (0 : Fin g → ℂ) η), D.Mark))
    (P : (A →+* ℂ) → D.Mark → Prop)
    (read : ∀ v ∈ closedBall 0 ε, ∀ h, P (x v) (y ⟨v, h⟩))
    {v₀ v₁ : Fin g → ℂ} (h₀ : v₀ ∈ closedBall 0 ε) (h₁ : v₁ ∈ closedBall 0 ε)
    (e₀ : v₀ ∈ closedBall 0 η) (e₁ : v₁ ∈ closedBall 0 η) :
    ∃ (θ : Path (x v₀) (x v₁)) (ψ : Path (y ⟨v₀, e₀⟩) (y ⟨v₁, e₁⟩)),
      (∀ t, θ t = x ((1 - (t : ℝ)) • v₀ + (t : ℝ) • v₁)) ∧
      ∀ t, P (θ t) (ψ t) := by
  let γ (t : unitInterval) := (1 - (t : ℝ)) • v₀ + (t : ℝ) • v₁
  have mem {r : ℝ} (a : v₀ ∈ closedBall 0 r) (b : v₁ ∈ closedBall 0 r) (t) :
      γ t ∈ closedBall 0 r :=
    convex_closedBall (0 : Fin g → ℂ) r a b
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  have ct : Continuous γ := by unfold γ; fun_prop
  let u (t : unitInterval) : ↥(closedBall (0 : Fin g → ℂ) η) := ⟨γ t, mem e₀ e₁ t⟩
  have cu : Continuous u := ct.subtype_mk (mem e₀ e₁)
  have cx : Continuous (fun t => x (γ t)) :=
    continuous_points.mpr fun a => (cont a).comp_continuous ct (mem h₀ h₁)
  have c₀ : u 0 = ⟨v₀, e₀⟩ := Subtype.ext (by simp [u, γ])
  have c₁ : u 1 = ⟨v₁, e₁⟩ := Subtype.ext (by simp [u, γ])
  let θ : Path (x v₀) (x v₁) := ⟨⟨_, cx⟩, by simp [γ], by simp [γ]⟩
  let ψ : Path (y ⟨v₀, e₀⟩) (y ⟨v₁, e₁⟩) :=
    ⟨⟨_, y.continuous.comp cu⟩, congrArg y c₀, congrArg y c₁⟩
  exact ⟨θ, ψ, fun _ => rfl, fun t => read _ (mem h₀ h₁ t) (mem e₀ e₁ t)⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
