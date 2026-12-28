import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport.Monodromy

/-!
# Return marks over a simply connected parameter space

For #2098 and #3672, doubt 1. An evaluation of the larger ring is
restricted to the common hall. A single initial mark picks the
continuation used for both arms.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

open AlgebraicGeometry PeriodRelations.Adelic.Relative in
/-- A continuous family of embeddings of an algebraic extension of ℚ
is constant on a preconnected parameter space. -/
theorem constant_field {K T : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [TopologicalSpace T] [PreconnectedSpace T] (q : T → K →+* ℂ)
    (cont : ∀ a, Continuous fun t => q t a) (t u : T) : q t = q u := by
  have c : Continuous fun v => Sp.pt (q v) := Sp.continuous_pt cont
  exact Function.LeftInverse.injective Sp.toRingHom_pt (EtaleTransport.stationary c t u)

/-- A single initial mark determines the continuation used for both directions
of the ordered-disk comparison in `trmark.tex` lines 155–186 and `trwindow.tex`
lines 92–116. The initial evaluation is the only scalar compatibility required.
Uniqueness is among continuous lifts with this initial mark. -/
theorem return_lift {T E : Type} [TopologicalSpace T] [SimplyConnectedSpace T]
    [LocallyPathConnectedSpace T] [CommRing E] (H : Hall) (i : H.A →+* E)
    (x : T → E →+* ℂ) (cont : ∀ b, Continuous fun t => x t b)
    (t₀ : T) (y₀ : H.Mark) (start : H.eval y₀ = (x t₀).comp i) :
    ∃! y : C(T, H.Mark), y t₀ = y₀ ∧ ∀ t, H.eval (y t) = (x t).comp i := by
  let q : T → H.E →+* ℂ := fun t => ((x t).comp i).comp (algebraMap H.E H.A)
  have compat (t : T) (a : H.E) :
      (x t).comp i (algebraMap H.E H.A a) = algebraMap H.E ℂ a := by
    have hq := constant_field q (fun b => cont (i (algebraMap H.E H.A b))) t t₀
    exact (DFunLike.congr_fun hq a).trans
      ((DFunLike.congr_fun start.symm (algebraMap H.E H.A a)).trans ((H.loc y₀).commutes a))
  let f : C(T, H.Pt) :=
    ⟨fun t => ⟨(x t).comp i, compat t⟩, (Sol.continuous_iff _).mpr fun b => cont (i b)⟩
  have init : H.loc y₀ = f t₀ := Sol.ext fun b => DFunLike.congr_fun start b
  obtain ⟨y, ⟨hy, proj⟩, uniq⟩ := H.covering.existsUnique_continuousMap_lifts f t₀ y₀ init
  refine ⟨y, ⟨hy, fun t => congrArg Sol.toRingHom (congrFun proj t)⟩, ?_⟩
  rintro z ⟨hz, zproj⟩
  exact uniq z ⟨hz, funext fun t => Sol.ext fun b => DFunLike.congr_fun (zproj t) b⟩

end SectionConjecture.LogBound.MarkedCharts
