import SectionConjecture.LogBound.SeedEstimates.ExpansionFlags
import SectionConjecture.LogBound.PeriodFlags.SeriesPrimitive

/-!
# The abelian logarithm with prescribed value in a formal chart

Mixed partials can be tested in the generic coefficient field. Once
they agree, every translated chart has exactly one logarithm with
the chosen constant vector. This choice is made for the whole series
and hence for all truncations together.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open PeriodFlags MvPowerSeries

variable {K : IntermediateField ℚ ℂ} {h d R : ℕ} {S : FlagData K h}
    {t : FrameData S d R} {D : Desk K} (c : JetChart t D)

namespace JetChart

set_option Elab.async false

/-- The regular matrix of the abelian logarithmic differential. -/
def logEntry (j l : Fin h) : D.A := c.entry (.inr (.inl (j, l)))

theorem logEntry_value (j l : Fin h) :
    D.val (c.logEntry j l) = S.dlog (S.δ j) l := c.value _

set_option maxHeartbeats 400000 in
/-- Derivatives of two regular functions agree in the chart whenever
their generic derivatives agree. The derivatives themselves need not
have been included among the entries of the regular ring. -/
theorem mixed_comparison (y : Fin h → ℂ) (ρ : D.A →+* (MvPowerSeries (Fin h) ℂ))
    (hy : ∀ j, ρ (c.entry (.inl j)) = (C (y j) : (MvPowerSeries (Fin h) ℂ)) + (X j : (MvPowerSeries (Fin h) ℂ)))
    (i j : Fin h) (a b : D.A)
    (eq : S.δ i (D.val a) = S.δ j (D.val b)) :
    pderiv i (ρ a) = pderiv j (ρ b) := by
  let : IsDomain (MvPowerSeries (Fin h) ℂ) := NoZeroDivisors.to_isDomain _
  let : CharZero (MvPowerSeries (Fin h) ℂ) := charZero_of_injective_ringHom (algebraMap ℚ (MvPowerSeries (Fin h) ℂ)).injective
  let ι := ChartField.includeRing (MvPowerSeries (Fin h) ℂ)
  obtain ⟨σ, reg⟩ := ChartField.embed D.val D.inj D.algebraic ρ (c.expansion_injective y ρ hy)
  choose Δ hd using fun j : Fin h => ChartField.extend_derivation (MvPowerSeries (Fin h) ℂ) (jetPartial j)
  have e (l : Fin h) : σ (S.y l) = ι (C (y l) + (X l : (MvPowerSeries (Fin h) ℂ))) := by
    rw [← hy]
    exact ((reg _).trans (congrArg σ (c.value (.inl l)))).symm
  have read (l : Fin h) (x : D.A) : ι (pderiv l (ρ x)) = σ (S.δ l (D.val x)) := by
    change ChartField.includeRing (MvPowerSeries (Fin h) ℂ) (jetPartial l (ρ x)) = _
    rw [← hd, reg]
    exact S.deriv_series σ ι Δ hd y e l (D.val x)
  exact ChartField.includeRing_injective (MvPowerSeries (Fin h) ℂ)
    ((read i a).trans ((congrArg σ eq).trans (read j b).symm))

theorem existsUnique_log (y : Fin h → ℂ) (ρ : D.A →+* (MvPowerSeries (Fin h) ℂ))
    (hy : ∀ j, ρ (c.entry (.inl j)) = (C (y j) : (MvPowerSeries (Fin h) ℂ)) + (X j : (MvPowerSeries (Fin h) ℂ)))
    (closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l))
    (z : Fin h → ℂ) :
    ∃! Z : Fin h → (MvPowerSeries (Fin h) ℂ), (∀ l, constantCoeff (Z l) = z l) ∧
      ∀ i l, jetPartial i (Z l) = ρ (c.logEntry i l) := by
  have comm (l i j : Fin h) :
      pderiv i (ρ (c.logEntry j l)) = pderiv j (ρ (c.logEntry i l)) := by
    apply c.mixed_comparison y ρ hy
    rw [logEntry_value, logEntry_value, closed i j l]
  choose Z hZ dZ using fun l =>
    exists_series_primitive (fun i => ρ (c.logEntry i l)) (comm l) (z l)
  refine ⟨Z, ⟨hZ, fun i l => dZ l i⟩, ?_⟩
  rintro Z' ⟨hZ', dZ'⟩
  funext l
  exact pderiv.ext (fun i => (dZ' i l).trans (dZ l i).symm) ((hZ' l).trans (hZ l).symm)

/-- A single denominator, independent of the logarithm's constant,
suffices for all the complex evaluations. -/
theorem logs_on_open
    (closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l)) :
    ∃ s : D.A, s ≠ 0 ∧ ∀ φ : D.A →+* ℂ, φ s ≠ 0 →
      ∃ ρ : D.A →+* (MvPowerSeries (Fin h) ℂ), Function.Injective ρ ∧ constantCoeff.comp ρ = φ ∧
        (∀ j, ρ (c.entry (.inl j)) = C (φ (c.entry (.inl j))) + (X j : (MvPowerSeries (Fin h) ℂ))) ∧
        ∀ z : Fin h → ℂ, ∃! Z : Fin h → (MvPowerSeries (Fin h) ℂ), (∀ l, constantCoeff (Z l) = z l) ∧
          ∀ i l, jetPartial i (Z l) = ρ (c.logEntry i l) := by
  obtain ⟨s, hs, all⟩ := c.expansions
  refine ⟨s, hs, fun φ hφ => ?_⟩
  obtain ⟨f, inj, atZero, chart⟩ := all φ hφ
  exact ⟨f, inj, atZero, chart, c.existsUnique_log _ f chart closed⟩

end JetChart
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
