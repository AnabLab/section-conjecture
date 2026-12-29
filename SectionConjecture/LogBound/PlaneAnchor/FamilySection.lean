import SectionConjecture.LogBound.PlaneAnchor.Joins
import SectionConjecture.LogBound.PlaneAnchor.LinkFamily

/-!
# The full Hom quotient in the section frame

The rays and projected matrices are exactly those used for descent.
The collapse and invariant column can be specified independently.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame.Family

open Matrix CurveAnchor
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable [Current] {S D W U : Hall} {n c : Type} [DecidableEq n] [Fintype n]
    {E : Edge D.A U.A} {E₀ : Edge S.A W.A} {ι : Pass S D} {k : Pass W U}
    {X : Coeff U n} {L : Coeff U (Fin 2)} {F : D.Mark → LinkFrame n}
    (A : Family E X L F) (h : Strict E₀ E ι.toHom k)
    (R : Rays E₀ ((block X L).toArithmeticSystem.pull k) n)
    (collapse : S.Mark → Matrix n c ℚ) (line : S.Mark → Fin 2 → ℚ)

/-- Retain the actual section rays and the projections of their pushed lifts. -/
def sectionFrame : SectionFrame E₀ n c n where
  ray := R.a
  collapse := collapse
  line := line
  projection s := (A.M (ι.lift s) (sectionRay h R.a s)).project

/-- Descent implies the quotient law on every arithmetic route of the section. -/
theorem quotientLaw {Y : Panel 2 S n} (hy : Y.toArithmeticSystem = R.system)
    (hq : ∀ s, R.q s = (A.M (ι.lift s) (sectionRay h R.a s)).project.map (algebraMap ℚ ℚ_[2])) :
    (A.sectionFrame h R collapse line).QuotientLaw Y
      (X.toArithmeticSystem.pull k) (L.toArithmeticSystem.pull k) := by
  intro s t r
  have har := R.system_ar s t r
  rw [← hy, hq s, hq t] at har
  have pull : (block X L).toArithmeticSystem.pull k =
      (X.toArithmeticSystem.pull k).tensor (L.toArithmeticSystem.pull k).dual := by
    rw [block, Coeff.tensor_toArithmeticSystem, Coeff.dual_toArithmeticSystem,
      ArithmeticSystem.pull_tensor, ArithmeticSystem.pull_dual]
  rw [← pull]
  exact har

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame.Family
