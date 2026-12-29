import SectionConjecture.LogBound.TorusSelection.StageTables
import SectionConjecture.LogBound.TorusSelection.AtDisplay

/-!
# The columns of the joint table

Trmark 95–119. For each code keep the stops of its actual display
on the centre used for the slot and composite systems. No new
ordering or new set of desk representatives is needed.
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

open SeedEstimates.GeneratingLine SeedEstimates.ArchSlice.Wire.ReferenceFeet
open SeedEstimates SeedEstimates.RootedSweep LegendreBlock MarkedCharts.HallFrames Transport
open Ordinary.Requests
open scoped Polynomial

variable {e : Setup l} {ε : ℝ} [Algebra K ℂ]
    {J : Type} [Finite J] (s : J → Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)


/-- The code indices remain those of the original plans. -/
abbrev StopFamily := ∀ (i : J) (c : (s i).plan.tree.Code), StopColumn (frameAt (s i).plan c)

section
variable {K₁ : Type} [Field K₁] [Algebra K K₁]
    (B₀ : Centre U (2 * p) K (⊤ : IntermediateField K K₁))
    (δ : Ed.1.A →+* B₀.ring) (e₁ : K₁ →+* ℂ)
    (hz : ∀ x : k, (e₁.comp B₀.M.genericPoint) (B₀.spreadChart (MvPolynomial.C x)) = σ x)

variable {M : ℕ}
  {L : IntermediateField K ℂ} {H : Centre U (2 * p) K L}
  (plans : ∀ j, DisplayTower s B₀ δ e₁ hz M j)
  (cmp : TupleOrigin.Comparisons B₀ e₁ (fun j => (plans j).origin) H)

variable {s B₀ δ e₁ hz}


/-- Take the column on the descent, using the given displays. -/
def columnsOf (e : Setup l) (G₀ : (displayFamily plans cmp e).Frames) : StopFamily s :=
  letI : Finite H.Fibre := CentreFibre.finite H.chart.centre H.ring
  displayedColumns (setup := e) plans cmp G₀

end

variable {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
  {ts : Finset Ed.1.A}

set_option maxHeartbeats 400000 in
/-- Price at one choice of centres before reading individual codes. -/
def StageCentres.columns (c : StageCentres (U := U) (K := K) (Ed := Ed) σ n ts)
    (M : ℕ) (t : ∀ j, DisplayTower s c.B₀ c.δ₀ c.e₁ c.hz.down M j)
    (cmp : TupleOrigin.Comparisons c.B₀ c.e₁ (fun j => (t j).origin) c.B)
    (e : Setup l) (G₀ : (displayFamily t cmp e).Frames) : StopFamily s :=
  columnsOf (s := s) t cmp e G₀


private def readDescent {C : Type*} {T : C → ℕ → Type*} {Bound : ℕ → Prop}
    {Shadow Sections : ∀ c m, T c m → Prop} {Comparison : ∀ c m, T c m → Type*}
    {Agrees : ∀ c m t, Comparison c m t → Prop}
    {Slots : C → Type*} {F : ∀ c m t, Comparison c m t → DisplayFamily}
    (a : descentTables C T Bound Shadow Sections Comparison Agrees Slots F)
    {X : Type*} (get : ∀ c m t (cmp : Comparison c m t), (F c m t cmp).Frames → X) :
    X :=
  get a.towers.centres a.towers.M a.towers.plans a.towers.cmp a.G₀

set_option maxHeartbeats 400000 in
/-- The two sides take their stops from this one table. -/
def columnFamily (A : StageTables (e := e) (U := U) (K := K) s σ ε n ts) : StopFamily s :=
  readDescent A (fun c m t cmp => StageCentres.columns (n := n) (ts := ts) s c m t cmp e)

end
end SectionConjecture.LogBound.TorusSelection.Coverage
