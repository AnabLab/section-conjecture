import SectionConjecture.LogBound.TorusSamples.ReservedRead
import SectionConjecture.LogBound.JointPlan.Centres.RelativePeriods

/-!
# Geometry at a lift of the retained torus centre

Trperiod 1050–1096 and trrank 7–38, 207–227. The labels and ordinary
chart only see the retained centre and embedding. The two path markings
can vary over the full fibre. The integer relation for the torsion path
makes the omitted step zero throughout the fibre.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSamples

noncomputable section

open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres

namespace Reserved

variable {h : ℕ} {V τ : Type}

/-- The torus endpoints are in the new block. The Lie coordinates
are in the old block. -/
def select (η : Fin h ↪ τ) (ι : Fin h ↪ V) : (Fin h ⊕ Fin h) ↪ V ⊕ τ :=
  (η.sumMap ι).trans (Equiv.sumComm _ _).toEmbedding

theorem endpoint (η : Fin h ↪ τ) (ι : Fin h ↪ V) (j : Fin h) :
    select η ι (.inl j) = .inr (η j) := rfl

theorem lie (η : Fin h ↪ τ) (ι : Fin h ↪ V) (j : Fin h) :
    select η ι (.inr j) = .inl (ι j) := rfl

/-- The two cycle bases and endpoint branches attached to one lift.
The integer period is measured in the basis of the arc chart. -/
structure Paths (h : ℕ) where
  basis : Bool → (Fin h → ℝ) ≃ₗ[ℝ] (Fin (h / 2) → ℂ)
  log : Bool → Fin (h / 2) → ℂ
  lower : Bool → Fin h → ℂ
  multiple : ℕ
  nonzero : multiple ≠ 0
  numerator : Fin h → ℤ
  period : basis true (fun j => (numerator j : ℝ)) = (multiple : ℝ) • log true

/-- Markings in integral and torsion coordinates. -/
def Paths.marking (p : Paths h) (e : Even h) : Bool → PeriodMarking e :=
  PeriodMarking.pair e p.basis p.log p.lower p.numerator p.multiple

/-- The input to the common choice of reference in Lemma 17.1. -/
theorem Paths.arc_zero (p : Paths h) (e : Even h) (j : Fin h) (hj : j.val < h / 2) :
    MvPolynomial.constantCoeff ((p.marking e true).coord (MvPolynomial.X j)) = 0 :=
  PeriodMarking.pair_zero e p.numerator p.basis p.log p.lower p.nonzero p.period j hj

end Reserved

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws MarkedCentres TorusCharts
attribute [local instance] Packet.ground Packet.tower

variable [Finite σ] [Finite ρ] [Algebra.IsAlgebraic ℚ k]
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i q : ℕ}
  {P : Packet r E D B W t i q} {a : P.Label}
  {τ : Type} [Finite τ] {V : Values l.T τ} {F : V.Presentation u}
  (L : RationalRows.ListBound H (F.slots ρ f.π.a)) (hv : V.Fits B)
  (graph : RationalJets.ExtendsChange) (smooth : H.Smooth) (C : Centre P a H)
  (w : qbar →+* ℂ) (M : FI) (d R : ℕ)
  (η : Fin (2 * f.π.a) ↪ τ) (ι : Fin (2 * f.π.a) ↪ Slots σ ρ f.π.a)
  (δ : Slots σ ρ f.π.a ⊕ τ → PowerSeries ℂ)
  (δ₀ : ∀ j, PowerSeries.constantCoeff (δ j) = 0)

/-- The change to the undivided smooth target is made after
adjoining the torus chart and clearing exactly the priced rows. -/
def reservedChart : LiftChart
    (Reserved.systems (Slots σ ρ f.π.a) τ T.chart.count M (2 * f.π.a) d R).shape
    (2 * f.π.a) R (Place.ofEmbedding (w.comp C.ext.toQ)) := by
  classical
  letI := Fintype.ofFinite (Slots σ ρ f.π.a)
  exact {
    pointVariables := Reserved.points (Slots σ ρ f.π.a) τ
    equationGenerators := Reserved.generators (Slots σ ρ f.π.a) τ T.chart.count
    torusAndLie := Reserved.select η ι
    ordinary := TorusCharts.entries hv C.g (r.level i)
    generators := reservedGenerators L (r.level i) R
    vanish := reservedGenerators_vanish L hv C R
    equationColumns := Equiv.refl _
    inputColumns := Equiv.refl _
    displacement := δ
    displacement_zero := δ₀
    smoothVariables := FI.of (Slots σ ρ f.π.a)
    smoothSystem := H.system.baseChange (w.comp C.ext.toQ)
    smoothCentre := (w.comp C.ext.toQ) ∘ (D.evaluate C.v.g z).entries u
    smoothAt := H.system.transfer (smooth C.v.g C.v.avoid) _ (w.comp C.ext.toQ).injective
    change := fun j => Classical.choice (reserved_change L hv graph smooth C w j)
  }

variable (ev : Even (2 * f.π.a)) (path : Reserved.Paths (2 * f.π.a))

/-- Use the prescribed common output columns. Time takes the first
extra variable and the other five remain reserved. -/
def reservedGeometry :
    LiftGeometry (Reserved.systems (Slots σ ρ f.π.a) τ T.chart.count M (2 * f.π.a) d R).shape
      ev R (Place.ofEmbedding (w.comp C.ext.toQ)) where
  chart := reservedChart L hv graph smooth C w M d R η ι δ δ₀
  marking := path.marking ev
  outputVariables := FixedColumns.outputVars (Reserved.points (Slots σ ρ f.π.a) τ)
  outputCoordinates := (Function.Embedding.refl _).sumMap
    ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  outputColumns := Equiv.refl _

local notation "liftAt" => reservedGeometry L hv graph smooth C w M d R η ι δ δ₀ ev

/-- The ordinary and formal charts are common to the entire fibre. -/
theorem chart_eq (other : Reserved.Paths (2 * f.π.a)) :
    (liftAt path).chart = (liftAt other).chart := rfl

/-- All lifts use a point register of the same size across levels. -/
theorem point_card :
    Nat.card (liftAt path).chart.pointVariables.α = Nat.card (Slots σ ρ f.π.a ⊕ τ) := rfl

/-- Omission at the origin in the torsion chart is independent of
the lift and of the choice of reference centre. -/
theorem omitted_zero : (liftAt path).omitted d = 0 :=
  PeriodMarking.omittedIndex_eq_zero_of_zero_constant _ d (path.arc_zero ev)

/-- The original test suffices for every representative over the
retained marked centre and embedding. -/
theorem read_ordinary (pad : MarkedPivots.StableUnderPadding) (hp : Passed L hv C R w) :
    (liftAt path).chart.ReadOrdinary r.window.toBand (r.round.k i) :=
  ordinaryAt_reservedGenerators L hv pad C R w hp

end
end SectionConjecture.LogBound.TorusSamples
