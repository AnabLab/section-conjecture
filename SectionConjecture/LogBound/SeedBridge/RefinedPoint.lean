import SectionConjecture.LogBound.SeedBridge.MarkedOrigin

/-!
# The initial point on each refined desk

The arithmetic point of every desk refinement induces the prescribed
evaluation on the hall carrying the abelian panel.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedBridge

open OAI.AlgebraicGeometry.ZilberPink Availability Period Nonstandard
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open AlgebraicGeometry Cell Module PlaneAnchor
open FlagGeneration FlagRealization Jacobi.PeriodGeneration KummerPanel
open FlagInterpolation GeometricDetection SeedEstimates.CircleSeed.GeometricTree Ordinary SeedCategory
open CategoryTheory Matrix MvPolynomial AGp SAV GeometricFamilies
open PeriodFlags TorusCharts Vertical AbelianPanel

variable {k K : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {Gav : AbVar k} {n : ℕ} {V : Universal Gav n} (U : ScalarOpen V.family)
    [Field K] [CharZero K] [Algebra k K] [Algebra K ℂ] [Algebra k ℂ] [IsScalarTower k K ℂ]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]


variable [Tangent.Current] {hh : U.h ≠ 0}
    {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}

local notation "h₀" => n + AGp.dim (model Gav)

variable {U}


/-- The evaluation on the starting panel is unchanged under the final refinement. -/
theorem MarkedOrigin.refined_point {X : SectorInputs U hh hinj} (O : MarkedOrigin X)
    {D : Desk O.M} (h : O.D ≤ D) :
    D.a.toRingHom.comp (X.p.comp (X.f.comp (O.g.comp (Desk.arrow h)))).ψ =
      X.H.eval (X.p₀.lift X.D₀.zero) := by
  rw [Pass.eval_lift, ← Desk.embed_comp]
  apply RingHom.ext
  intro z
  change D.a ((Desk.arrow h).ψ (O.g.ψ (X.f.ψ (X.p.ψ z)))) = (X.D₀.val (X.p₀.ψ z)).val
  rw [← D.eq, Desk.arrow_val]
  exact (O.read _).trans (O.original z)

end SectionConjecture.LogBound.SeedBridge
