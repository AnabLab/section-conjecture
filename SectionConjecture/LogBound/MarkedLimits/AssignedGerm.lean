import SectionConjecture.LogBound.MarkedLimits.GermSeries

/-!
# The common Taylor series of an assigned lift

Trperiod 946–969 and 1046–1089. The coordinates are evaluated on
the marked division at its actual embedding. Choose the branch by
the long root before specifying the lower entries of the marking.
Its constant is the full logarithm, so the period calculation can
be read directly on the Taylor series supplied to the common row.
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

open AlgebraicGeometry OAI.NumberTheory.Transcendence.Analytic Matrix
open TorusExpansion SharedBox

set_option maxHeartbeats 400000 in
/-- Fix the chosen paths and a rational Lie frame. At the ordinary
point use the actual new slots of the tape. The inverse and logarithm
are common to every choice of lower marking. The numerical equality
with the marked path is measured on the constant coefficients, in
the same frame as the integral numerator at the arc. Use the frame
from #3314 when reading the Lie slots of the tape. -/
theorem assigned_common_germ (logs : OutcomeLogs sel y₀ C T₀ M a v)
    (ht : M • T₀ = 0)
    (D₀ : Module.Basis (Fin (2 * f.π.a)) k l.φ.W.E.total.ratLie)
    {n : ℕ} {U₀ : TorusCharts.ScalarChart (V := l.φ.W.family) T₀ (Fin n)}
    (P : U₀.Pullback l.sectionAtZero) (hv : P.values.Fits B) (en : 2 * f.π.a = n)
    (het : (MvPolynomial.eval₂Hom (algebraMap k (Localization.Away U₀.h))
      (fun i => (U₀.y i).val)).Etale) :
    let ψ := commonEmbedding sel y₀ C
    let x₀ := fun j => ψ (TorusCharts.entries hv C.g (r.level i) (.inr (finCongr en j)))
    ScalarGerm f.π.toProjector ψ l.φ.W F.w.c v D₀ P en (C.g.q (r.level i))
      (TorusCharts.marked_unit hv C.g (r.level i)) logs x₀ a.root :=
  germ_of_horizontal f.π.toProjector (commonEmbedding sel y₀ C) l.φ.W F.w.c v D₀ P en
    (C.g.q (r.level i)) (TorusCharts.marked_unit hv C.g (r.level i)) logs het
    (assigned_horizontal sel y₀ C T₀ M a v logs ht D₀)

end
end SectionConjecture.LogBound.MarkedLimits
