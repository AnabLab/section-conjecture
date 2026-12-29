import SectionConjecture.LogBound.TorusSelection.CentreDisplay
import SectionConjecture.LogBound.TorusSelection.DisplayPrices

/-!
# Stop columns of the displayed request tensors

The column uses the frame chosen on the common centre. Keep the original
request indices so the price menu can recover the same tower at issue.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {K : Type} [Field K]
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
  {σ : k →+* ℂ}

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

open SeedEstimates.GeneratingLine Ordinary.Requests
open scoped Polynomial

variable {K₁ : Type} [Field K₁] [Algebra K K₁]
    {J : Type} [Finite J]
    (s : J → Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)
    (B₀ : Centre U (2 * p) K (⊤ : IntermediateField K K₁))
    (δ : Ed.1.A →+* B₀.ring) (e : K₁ →+* ℂ)
    (hz : ∀ x : k, (e.comp B₀.M.genericPoint) (B₀.spreadChart (MvPolynomial.C x)) = σ x)


open SeedEstimates SeedEstimates.RootedSweep LegendreBlock Polynomial

variable [Algebra K ℂ] {M : ℕ}
  {L : IntermediateField K ℂ} {H : Centre U (2 * p) K L}
  (plans : ∀ j, DisplayTower s B₀ δ e hz M j)
  (cmp : TupleOrigin.Comparisons B₀ e (fun j => (plans j).origin) H)

variable {s B₀ δ e hz}
variable {setup : Setup l} [Finite H.Fibre]

/-- Use the original desk and code indices, without an extra choice of ordering. -/
abbrev displayedColumns
    (G₀ : ∀ j, (atDisplay plans cmp j).Display setup M (plans j).det)
    (i : J) (c : (s i).plan.tree.Code) :
    StopColumn (Ordinary.Requests.frameAt (s i).plan c) :=
  CodeSeed.Display.column (G₀ ⟨i,c⟩)

end
end SectionConjecture.LogBound.TorusSelection.Coverage
