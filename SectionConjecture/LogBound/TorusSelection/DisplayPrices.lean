import SectionConjecture.LogBound.TorusSelection.CompositeJoint
import SectionConjecture.LogBound.TorusSelection.PlanStops

/-!
# Price a displayed code using the ledger frame

Use the point and the tour of the displayed code before passing to
its registered windows. The ledger equality is independent of the
windows. The code still determines the ordered tensor.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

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
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {σ : k →+* ℂ}

open SeedEstimates.GeneratingLine
open scoped Polynomial

open SeedEstimates SeedEstimates.RootedSweep MarkedCharts.HallFrames
open Transport
open SectionConjecture.LogBound.LegendreBlock

variable [CharZero k] [IsAlgClosed k]

namespace CodeSeed

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {O₀ : VariationTuple}
    {V₀ : TensorPresentation O₀ I₀} (a : CodeSeed σ B.spreadChart V₀)

open Matrix Polynomial ArchSlice.Wire.ReferenceFeet
local instance displayPriceDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Algebra.IsAlgebraic ℚ k]


variable {a} {e : Setup l} {n det : ℕ}


variable [Finite B.Fibre] (d : a.Display e n det)

namespace Display

/-- The very column supplied to `ModelCert.displayedMenu` for this code. -/
abbrev column : StopColumn I₀ := StopColumn.ofTower d.u d.cov

/-- The heights, visits and excursions are read at the same mark. -/
theorem lengths :
    d.column.steps = d.u.tour.m ∧ d.column.length = d.u.tour.n := ⟨rfl, rfl⟩

/-- Replacing the windows keeps the displayed line and all its levels. -/
theorem in_ledger {entry : Σ J, SeedFrames J} (h : d.Names entry) :
    (⟨d.column.cover.C.W, d.column.cover.toSeedFrames⟩ : Σ J, SeedFrames J) = entry :=
  h (fun _ : Unit => ∅)

end Display
end CodeSeed
end
end SectionConjecture.LogBound.TorusSelection.Coverage
