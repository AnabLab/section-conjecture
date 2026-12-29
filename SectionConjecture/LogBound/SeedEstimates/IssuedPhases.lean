import SectionConjecture.LogBound.SeedEstimates.CuspPhase
import OAI.AlgebraicGeometry.ZilberPink.Availability.Symbol
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ReplicaUniformity

/-!
# All sampling points and prescribed root angles on the same label type

Keep both coordinates of the spin. The sampling point uses the first
independent choice and the phase keeps the full logarithm of the second,
including its turn.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates Nonstandard

theorem circle_spin (ℓ : PrescribedBranch ℂ) {z : ℂ} (hz : ‖z‖ = Real.exp (-ℓ.S true))
    {α : ℝ} (ha : α ∈ Set.range (rootAngle ℓ)) :
    ∃ θ : Spin, swirl (ℓ.S true) θ = z ∧ rootAngle ℓ θ = α := by
  obtain ⟨θ, rfl⟩ := ha
  let r : ℝ := Real.exp (-ℓ.S true)
  have pos : 0 < r := Real.exp_pos _
  have nz : (r : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  let t : Circle := ⟨z / r, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos, hz]
    exact div_self pos.ne'⟩
  exact ⟨fun a => if a then t else θ false, mul_div_cancel₀ z nz, rfl⟩

theorem circle_log (ℓ : PrescribedBranch ℂ) (α : ℝ) :
    ‖Puiseux.q (cuspLog ℓ α)‖ = Real.exp (-ℓ.S false) := by
  rw [← phase_turn, Puiseux.q_add, Tangent.q_int, mul_one]
  exact (phase_bounds ℓ α).1

/-- The same spin indexes both the reading of the sector and the turn.
The two depths are the ones used by the displayed grid and the stage. -/
theorem circle_phases :
    ∀ᵂ M, ∀ (ℓ : ★(PrescribedBranch ℂ)) (S : Transport.Scale) (β : ★ℝ),
      ☆(ℓ.S true) = S.k ^ β → ☆(ℓ.S false) = S.C * S.k →
      ∃ ph : ★Spin → S.Phase β,
        (∀ θ, (ph θ).s = ☆(swirl (ℓ.S true) θ) ∧
          (ph θ).τ = ☆(cuspLog ℓ (rootAngle ℓ θ)) ∧
          (ph θ).sector = ☆(phase ℓ (rootAngle ℓ θ)) ∧
          (ph θ).turn = ☆(turn ℓ (rootAngle ℓ θ))) ∧
        ∀ z, cnorm z = sExp (-☆(ℓ.S true)) → ∀ α : ★ℝ, ☆(α ∈ Set.range (rootAngle ℓ)) →
          ∃ θ, (ph θ).s = z ∧ ☆(rootAngle ℓ θ) = α := by
  eventually M =>
  intro ℓ S β sample cusp
  have h (θ : ★Spin) : cnorm ☆(swirl (ℓ.S true) θ) = S.rs β := by
    rw [Scale.rs, ← sample]
    transfer
    exact norm_swirl _ _
  have q (θ : ★Spin) : cnorm ☆(Puiseux.q (cuspLog ℓ (rootAngle ℓ θ))) = S.rw := by
    rw [Scale.rw, ← cusp]
    transfer
    exact circle_log _ _
  let ph (θ : ★Spin) : S.Phase β :=
    ⟨☆(swirl (ℓ.S true) θ), ☆(cuspLog ℓ (rootAngle ℓ θ)), h θ, by
      have e := q θ
      transfer [e]
      exact e⟩
  refine ⟨ph, fun θ => ⟨rfl, rfl, ?_, ?_⟩, ?_⟩
  · unfold Scale.Phase.sector Scale.Phase.turn ph
    transfer
    rfl
  · unfold Scale.Phase.turn ph
    transfer
    rfl
  · intro z hz α ha
    change ∃ θ : ★Spin, ☆(swirl (ℓ.S true) θ) = z ∧ ☆(rootAngle ℓ θ) = α
    transfer [hz, ha]
    exact circle_spin _ hz ha

end SectionConjecture.LogBound.SeedEstimates.M5
