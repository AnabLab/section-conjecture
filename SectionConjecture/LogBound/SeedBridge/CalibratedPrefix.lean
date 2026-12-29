import SectionConjecture.LogBound.SeedBridge.AbelianPrefix
import SectionConjecture.LogBound.AbelianPanel.IntegralChoice

/-!
# Integral marking on the final principal chart

Repeat the jet comparison in the Lie basis of the integral frame.
This preserves the section used by the incidence calculation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open OAI.AlgebraicGeometry.ZilberPink Availability Period Nonstandard
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open AlgebraicGeometry Cell Module PlaneAnchor
open FlagGeneration FlagRealization Jacobi.PeriodGeneration KummerPanel
open FlagInterpolation GeometricDetection SeedEstimates.CircleSeed.GeometricTree
open Ordinary SeedCategory
open CategoryTheory Matrix MvPolynomial AGp SAV GeometricFamilies
open PeriodFlags TorusCharts Vertical AbelianPanel

variable [Tangent.Current]
variable {k K : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {Gav : AbVar k} {n : ℕ} {V : Universal Gav n} (U : ScalarOpen V.family)
    [Field K] [CharZero K] [Algebra k K] [Algebra K ℂ] [Algebra k ℂ] [IsScalarTower k K ℂ]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]

variable {hh : U.h ≠ 0} {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}
    {E₀ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E₀] {S : Jacobi.AffineChart E₀}
    {G : AGp (Sp S.H.E)} {Ev : G.VecExt} {ι₀ : Sp k ⟶ Sp S.H.E} {cartG : Cart ι₀ (model Gav) G}
    {cart : Cart ι₀ V.E.total Ev.total}

variable {U}

omit [Tangent.Current] in
/-- Change the marking before the sector construction, keeping the same
section and logarithm on the same chart and the same generic desk. -/
theorem AbelianPrefix.integralize (P : AbelianPrefix U hh hinj S G Ev ι₀ cartG cart) :
    ∃ Q : AbelianPrefix U hh hinj S G Ev ι₀ cartG cart,
      Q.Z = P.Z ∧ Q.A.Calibrated Q.abVar := by
  obtain ⟨a', A', ha⟩ := calibrated_standard P.abVar P.universal P.a P.hL
  obtain ⟨t', ht', orig'⟩ :=
    A'.scalar_jets U P.hL P.D₀ P.p₀ cart P.e P.hgen hh hinj P.t P.σ
      (fun j => by rw [P.ht, P.read, P.coord]) P.hσ
  exact ⟨{ P with
    a := a', A := A', t := t', orig := orig'
    ht := fun j => (congrFun ht' j).trans (P.ht j) }, rfl, ha⟩

end SectionConjecture.LogBound.SeedBridge
