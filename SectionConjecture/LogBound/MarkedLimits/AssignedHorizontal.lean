import SectionConjecture.LogBound.MarkedLimits.TargetPeriods

/-!
# The horizontal periods of the actual assigned root

Use the very same chart at the retained place as for the projected
logarithm in the working box. The basis is chosen independently of
the individual lower markings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedLimits

noncomputable section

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
  {α : Rate T.forms} {K : IntermediateField ℚ k} {ex : ℕ}
  {H : D.ListOnOpen z α K ex}
  {B : Disk l.T ℂ_[p]} {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowAssembly RowLaws VolumeComparison.PriceSelection
open PadicSchanuel.LocalWeights Construction

variable {F : Prescription D} {e : Level r E B t d R F i}
  (sel : ℕ → ℕ) (y₀ : (e.stage.T.retain sel).experiment.Outcome)
open AffinePackets.Graph.Extensions

open JointPlan.Centres.PeriodMarking PathReadings
attribute [local instance] PathReadings.base

open MarkedCentres

variable (C : Centre e.pkt (e.basePoint sel y₀).2.1 H)
  (T₀ : l.φ.W.family.B k) (M : ℕ) {j : ℕ} (a : Full C T₀ j)
  (v : Trace.Space f.π.a ≃ₗ[ℂ] (model f.π.A).Lie (Vertical.base f.π.F ℂ))

/-- Full logarithms of the assigned root, its common endpoint and
the arc, with the torsion numerator in the chosen rational Lie basis. -/
theorem assigned_horizontal (logs : OutcomeLogs sel y₀ C T₀ M a v)
    (ht : M • T₀ = 0)
    (D₀ : Module.Basis (Fin (2 * f.π.a)) k l.φ.W.E.total.ratLie) :
    SharedBox.Horizontal f.π.toProjector (commonEmbedding sel y₀ C)
      l.φ.W F.w.c v D₀ logs a.root T₀ (T₀ + sectionValue C) :=
  SharedBox.horizontal_logs f.π.toProjector (commonEmbedding sel y₀ C)
    l.φ.W F.w.c v D₀ logs a.root T₀ (T₀ + sectionValue C) a.projects ht
    logs.values.1 logs.values.2.2.2

end
end SectionConjecture.LogBound.MarkedLimits
