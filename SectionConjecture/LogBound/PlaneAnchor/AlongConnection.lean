import OAI.NumberTheory.Transcendence.IteratedPeriods.HorizontalComparisonMaps
import SectionConjecture.LogBound.PlaneAnchor.AlongPlot

/-!
# The tangential connection of the plane chart
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport MvPolynomial
open Filter Topology
open scoped KaehlerDifferential Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    (P : PlaneChart S z F) {B : Hall} (b : Hom B S.H) (G : τ → B.A)

open MarkedStrip
open OAI.NumberTheory.Transcendence.IteratedPeriods (HasMatrixDerivAtZero)

variable {P b G} {n : Type} [Fintype n] [DecidableEq n] {V : Panel 2 P.star.U.H n}

/-- Pull the given expansions back along the selected section. -/
def alongFamily {Y : Type*} [TopologicalSpace Y] (d : C(B.Pt, Y))
    (T : ∀ y : Y, MarkedStrip V (y, (0 : ℂ)) Prod.snd) (s : B.Pt) :
    MarkedStrip V (s, (0 : ℂ)) Prod.snd :=
  let f : B.Pt × ℂ → Y × ℂ := fun x => (d x.1, x.2)
  have cf : Continuous f := (d.continuous.comp continuous_fst).prodMk continuous_snd
  have tend : Tendsto f (𝓝 (s, (0 : ℂ))) (𝓝 (d s, (0 : ℂ))) := cf.continuousAt
  { mark := (T (d s)).mark ∘ f
    N := (T (d s)).N
    square := (T (d s)).square
    U := (T (d s)).U ∘ f
    unit := (T (d s)).unit
    regular := (tend.eventually (T (d s)).regular).mono
      fun _ h => h.comp cf.continuousAt
    loc := by filter_upwards [tend.eventually (T (d s)).loc] with _ h using h
    period := by filter_upwards [tend.eventually (T (d s)).period] with _ h using h }

/-- One tangential connection for all marked plots of a section.
Its derivative is that of the original frame on the whole face,
restricted along the section, as required by the quotient comparison. -/
theorem plane_tangential {Y : Type*} [TopologicalSpace Y] (d : C(B.Pt, Y))
    (T : ∀ y : Y, MarkedStrip V (y, (0 : ℂ)) Prod.snd)
    (located : ∀ s, P.Located (alongFamily d T s).mark (b.pt ∘ Prod.fst)
      (fun x j => x.1 (G j)) (s, 0) Prod.snd)
    (hu : ∀ (g : Plot B) i j, let y := fun z => d (B.loc (g.pt z))
      AnalyticAt ℂ (fun x : ℂ × ℂ => (T (y 0)).U (y x.1, x.2) i j) (0, 0))
    (hc : Continuous V.P) (lift : PlotLaw P.star.U.H) (sheet : SheetLaw V)
    (analytic : P.ChartAnalytic) (frac : P.FaceFraction)
    (expansion : P.TangentExpansion b G) (common : CommonDenominator B.A)
    (coeff : HitCoefficient B) :
    ∃ ω : Matrix n n Ω[B.A⁄ℚ], ∀ g : Plot B,
      let y := fun z => d (B.loc (g.pt z))
      let U := fun z => (T (y 0)).U (y z, 0)
      HasMatrixDerivAtZero U (U 0 * ω.map g.hit) := by
  choose ω hω using fun i j => P.along_hit b G frac expansion common coeff (V.conn i j)
  refine ⟨Matrix.of ω, fun g => ?_⟩
  obtain ⟨M, sweeps, values⟩ := Located.parallel g (T := alongFamily d T _)
    (located _) analytic lift expansion
  obtain ⟨W, hW, he, der⟩ := sweeps.tangential lift sheet hc rfl (hu g)
  have eq : W 0 = (Matrix.of ω).map g.hit := by
    ext i j
    refine hω i j g (fun r => W r i j) (hW i j).continuousAt ?_
    filter_upwards [values, he] with r hr hw
    obtain ⟨p, hp, h⟩ := hr
    exact ⟨p, hp, congrArg (fun A : Matrix n n ℂ => A i j) (h.trans hw.symm)⟩
  rw [eq] at der
  exact der

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
