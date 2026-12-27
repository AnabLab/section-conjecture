import SectionConjecture.LogBound.SeedEstimates.PlacedGrade
import SectionConjecture.LogBound.SeedEstimates.CuspPhase
import SectionConjecture.LogBound.SeedEstimates.GradeRays
import SectionConjecture.LogBound.SeedEstimates.IssuedReturn

/-!
# The tensor presentation at the actual sampling logarithm

Trmark 187–220 and trcal 114–189. The two grade rays share the
whole phase, including the integral turn. Apply the two presentation
comparisons before taking the dual and tensor product.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.Displaced.Grade

open OAI.AlgebraicGeometry.ZilberPink Availability Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open RootedSweep

variable [Current] {I : Type} [DecidableEq I] [Fintype I] {g : Grade I}
    {N m : ℕ} {ℓ : PrescribedBranch ℂ}

local notation "a₁" => g.X.b.arc g.p.x g.left
local notation "a₂" => g.X.b.arc g.p.x g.right

theorem Fits.presentation (fits : g.Fits N (ℓ.S true) (M5.rootAngle ℓ))
    (good : g.X.flower.Ready m)
    (phase : ∀ s α, g.phase s α + g.turn s α = M5.cuspLog ℓ α) (x θ : Circle) :
    let z := pair x θ
    let s := swirl (ℓ.S true) z
    let α := M5.rootAngle ℓ z
    ∃ τ : ℂ, Source.AtAngles ℓ x θ s τ ∧
      ((good.side (a₁)).tensor (good.side (a₂)).dual).Hit g.p.φ s τ (g.mark s α) := by
  intro z s α
  obtain ⟨l, r, el, er⟩ := fits.lifts z
  refine ⟨g.phase s α + g.turn s α, ⟨rfl, phase s α⟩, ?_⟩
  exact (good.side_hit (a₁) ⟨l, el⟩).tensor (good.side_hit (a₂) ⟨r, er⟩).dual

open Matrix ArchSlice.Wire.Letters

local notation "g₀" => Grade.mk g.X
  (EmbeddingReturn.mk g.p.y g.p.y (RingHom.id ℂ) rfl)
  (g.p.φ ∘ g.left) (g.p.φ ∘ g.right) g.phase g.turn

local notation "a₃" => g.X.b.arc g.p.y (g.p.φ ∘ g.left)
local notation "a₄" => g.X.b.arc g.p.y (g.p.φ ∘ g.right)
local notation "atSpin" => (fun (v : Grade I) z =>
  Grade.mark v (swirl (ℓ.S true) z) (M5.rootAngle ℓ z))

/-- Use the change of home at the one fixed sample. All later phases
use that same change and both presentations based at the target. -/
theorem Fits.at_target (fits : g.Fits N (ℓ.S true) (M5.rootAngle ℓ))
    (good : g.X.flower.Ready m)
    (phase : ∀ s α, g.phase s α + g.turn s α = M5.cuspLog ℓ α)
    (change : ∀ {s₀ : ℂ} {α₀ : ℝ}, (g.mark s₀ α₀).Regular →
      ((g₀).mark s₀ α₀).Regular →
      ∃ d : GL (I × I) ℤ_[2], ∀ (s : ℂ) (α : ℝ), ((g₀).mark s α).Regular →
        g.mark s α = placed d ((g₀).mark s α)) :
    ∃ d : GL (I × I) ℤ_[2],
      (∀ z, atSpin g z = placed d (atSpin (g₀) z)) ∧
      (∀ z, (atSpin g z).B.L < N) ∧
      ∀ x θ, ∃ s τ, Source.AtAngles ℓ x θ s τ ∧
        ((good.side (a₃)).tensor (good.side (a₄)).dual).Hit (RingHom.id ℂ) s τ
          (atSpin (g₀) (pair x θ)) := by
  have same : (g₀).Fits N (ℓ.S true) (M5.rootAngle ℓ) := fits
  obtain ⟨d, h⟩ := change (g.regular fits 1).1 ((g₀).regular same 1).1
  refine ⟨d, fun z => h _ _ ((g₀).regular same z).1, fun z => (g.regular fits z).2, ?_⟩
  intro x θ
  obtain ⟨τ, angles, hit⟩ := same.presentation good phase x θ
  exact ⟨_, τ, angles, hit⟩

end SectionConjecture.LogBound.SeedEstimates.Displaced.Grade
