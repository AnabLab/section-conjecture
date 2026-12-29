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

open SeedEstimates MarkedCharts.HallFrames PuiseuxBounds Transport TraceCharts
open SeedEstimates.RootedSweep SeedEstimates.ArchSlice.Wire.ReferenceFeet
open SeedEstimates.GeneratingLine SectionConjecture.LogBound.LegendreBlock
open scoped Polynomial

local instance displayPriceDigit : Digit := ⟨2, Nat.prime_two⟩

/-- The code's raw column, the lengths of its tour and the predicate
identifying the chosen window family with a ledger entry. -/
structure ColumnData (I : Type) [Fintype I] [DecidableEq I] where
  col : StopColumn I
  m : ℕ
  n : ℕ
  names : (Σ J, SeedFrames J) → Prop
  lengths : col.steps = m ∧ col.length = n
  listed : ∀ entry, names entry →
    (⟨col.cover.C.W, col.cover.toSeedFrames⟩ : Σ J, SeedFrames J) = entry

namespace StopColumn

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {g N : ℕ} {U₀ : Universal G g} {U : ScalarOpen U₀.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {H : Centre U N K L} {σ : k →+* ℂ}
    {O : OriginChart G} {r₀ : U₀.family.Normalized O} {ι : Type} {z₀ : ι → O.R}
    {R : Type} [CommRing R] [IsDomain R]
    {f : MvPolynomial (Fin (g + (model G).dim)) k →+* H.ring} {A : RationalChart f}
    {p : H.ring[X] →+* R} {q : R →+* H.ring} {D : MovingChart A p q}
    {z : H.ring →+* ℂ} {hσ : ∀ i : k, z (f (MvPolynomial.C i)) = σ i}
    {C : Cage (D.orderedHall σ z hσ)}
    {I : Type} [Fintype I] [DecidableEq I]
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {π : T → (D.orderedHall σ z hσ).Pt} {Y : VariationTuple}
    {V : TensorPresentation Y I} {arm : ∀ j, Pass C.W (Y.U j)}
    {place : Placement C P (fun t => (π t).toRingHom)}
    {n det bound : ℕ} {F : NamedFrame V arm place n det bound}
    {n₀ : ℕ}

variable {aux : C.aux = 1}
    (u : TowerStops σ r₀ z₀ D F n₀ aux)
    (cov : IsCoveringMap π) [Finite H.Fibre]

/-- The ledger can be evaluated at the very singletons of `raw`.
Neither the choice of windows nor a change of their index affects
the line or its seed frames. -/
def withLedger : ColumnData I where
  col := ofTower u cov
  m := u.tour.m
  n := u.tour.n
  names entry := ∀ {Tag : Type} (W : Tag → Set T),
    (⟨(F.cover cov W).C.W, (F.cover cov W).toSeedFrames⟩ : Σ J, SeedFrames J) = entry
  lengths := ⟨rfl, rfl⟩
  listed _ h := h (fun j : H.Fibre => {P.base (u.y j)})

end StopColumn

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

variable [Algebra.IsAlgebraic ℚ k]

variable {a} {e : Setup l} {n det : ℕ}

variable [Finite B.Fibre] (d : a.Display e n det)

namespace Display

/-- Use the tower and covering map of the displayed code. -/
abbrev data : ColumnData I₀ := StopColumn.withLedger d.u d.cov

/-- The very column supplied to `ModelCert.displayedMenu` for this code. -/
abbrev column : StopColumn I₀ := d.data.col

/-- The heights, visits and excursions are read at the same mark. -/
theorem lengths :
    d.column.steps = d.data.m ∧ d.column.length = d.data.n :=
  d.data.lengths

/-- Replacing the windows keeps the displayed line and all its levels. -/
theorem in_ledger {entry : Σ J, SeedFrames J} (h : d.data.names entry) :
    (⟨d.column.cover.C.W, d.column.cover.toSeedFrames⟩ : Σ J, SeedFrames J) = entry :=
  d.data.listed entry h

end Display
end CodeSeed
end
end SectionConjecture.LogBound.TorusSelection.Coverage
