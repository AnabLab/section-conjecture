import SectionConjecture.LogBound.LegendreBlock.Tones
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.AnalyticCoordinates
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.PolarShifts
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# The archimedean chart for the paired Legendre block

Use the constant pairing and the moving flag of the very same
variation whose shifts give the integral changes of marking.
The hypotheses along a fibre control both chart coordinates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.Lines

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Matrix
open Filter
open scoped Topology

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {c : E}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {a : Pair c}
    (l : Lines P a) (aux : ∀ t, P.aux t = 1)

def arch : ArchChart (l.marked aux) where
  B _ := a.variation.pairing
  F x := a.variation.F (l.mark x)

theorem turn (x z : P.Y) (p : P.co x = P.co z) :
    (l.marked aux).turn x z p =
      (a.variation.shift (l.mark x) (l.mark z) (l.overlaps x z p)).val.map (algebraMap ℚ ℂ) := by
  rw [← l.moveQ x z p]
  ext i j
  change (l.move x z p).val.map (Int.castRingHom ℂ) i j =
    algebraMap ℚ ℂ (algebraMap ℤ ℚ _)
  simp

theorem analytic (g : ℂ → P.Y) (z : ℂ)
    (hb : ∀ᶠ w in 𝓝 z, P.base (g w) = P.base (g z))
    (ha : AnalyticAt ℂ (P.z ∘ g) z) (u : (chart c).open.A) :
    AnalyticAt ℂ (fun w => (chart c).U.loc (l.mark (g w)) u) z := by
  apply (chart c).open.analyticAt (f := fun w => (chart c).U.loc (l.mark (g w))) _ u
  rintro (_|i)
  · simp only [l.agrees, l.place, splice]
    exact ha
  · refine (analyticAt_const (v := l.y (P.base (g z)))).congr ?_
    filter_upwards [hb] with w hw
    rw [l.agrees, l.place]
    exact congrArg l.y hw.symm

/-- The paired system is supported in degrees −1, 0 and 1. -/
theorem fits (x : P.Y) {N : ℕ} (hN : 1 ≤ N) :
    FlagInterpolation.Fits N (a.variation.F (l.mark x)) := by
  rw [HodgeMetric.PeriodVariation.F, a.filtration]
  apply FlagInterpolation.Fits.push _ (a.variation.P _).isUnit
  apply FlagInterpolation.InScale.fits
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp <;> omega

/-- Both endpoint tests may use any grid range containing [-1,1]. -/
theorem plays {N : ℕ} (hN : 1 ≤ N) : (l.arch aux).Plays N where
  antipodal x := by
    have h := a.good.anti (l.mark x)
    rw [a.weight] at h
    exact h
  fits x := l.fits x hN
  pair_local := IsLocallyConstant.const _
  pair_change x y p := by
    rw [l.turn]
    exact a.good.isom _ _ _
  change x y p := by
    rw [l.turn]
    exact a.good.flag_step _ _ _
  horizontal g z hc hb ha :=
    a.good.horizontal (l.mark ∘ g) z (l.mark.continuous.continuousAt.comp hc)
      (l.analytic g z hb ha)
  tones := l.tones aux

end
end SectionConjecture.LogBound.LegendreBlock.Lines
