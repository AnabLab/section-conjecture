import SectionConjecture.LogBound.MarkedLimits.AssignedCommonLog
import SectionConjecture.LogBound.AbelianPanel.CommonLogLift
import SectionConjecture.LogBound.TorusCharts.CommonSection
import SectionConjecture.LogBound.TorusCharts.Marked

/-!
# Common calibration at the assigned level

The translated section is the full multiple of the actual long root
at this draw. Calibrate a continuous logarithm there, leaving the
choice of holomorphic coordinates until the panel has been constructed.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.MarkedLimits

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

open AlgebraicGeometry SharedBox
attribute [local instance] AGp.ExpTheory.assembled

open CategoryTheory PeriodBounds.MarkedSystems

variable {U₀ : TorusCharts.ScalarOpen l.φ.W.family} {a₀ : U₀.At T₀}
    (P : (U₀.atCentre a₀).Pullback l.sectionAtZero) (hv : P.values.Fits B)
    {J : Hall} {Y : AGp (Sp J.E)} (E₀ : Y.VecExt) {u₀ : Sp k ⟶ Sp J.E}
    (β : AGp.Cart u₀ l.φ.W.E.total E₀.total)
    (e₀ : u₀.pt (Sp.pt (commonEmbedding sel y₀ C).toRingHom) = AbelianPanel.base J)
    (f₀ : J.A →+* Localization.Away U₀.h)
    (hf₀ : (Sp.pt (algebraMap J.E J.A)).map f₀ =
      u₀.pt (Vertical.base k (Localization.Away U₀.h)))
    (Z : E₀.total.pt (Sp.pt (algebraMap J.E J.A)))
    (hz : E₀.total.map f₀ hf₀ Z = β.pt rfl U₀.openSection)
    (t₀ : J.Mark)
    (mark : J.eval t₀ = ((commonEmbedding sel y₀ C).toRingHom.comp
      (U₀.commonEval P (C.g.q (r.level i)) (TorusCharts.marked_unit hv C.g (r.level i))).toRingHom).comp f₀)

include hz mark in
set_option maxHeartbeats 400000 in
theorem assigned_panel_endpoint :
    AbelianPanel.atMark E₀.total Z t₀ = β.pt e₀ ((2 ^ (j + r.level i) : ℕ) •
      pointAt f.π.toProjector (commonEmbedding sel y₀ C) l.φ.W a.root) := by
  rw [← map_nsmul, a.projects]
  exact U₀.openSection_common P (C.g.q (r.level i)) (TorusCharts.marked_unit hv C.g (r.level i))
    β e₀ f₀ hf₀ Z hz _ (at_point f.π.toProjector (commonEmbedding sel y₀ C)) t₀ mark

include hz mark in
set_option maxHeartbeats 400000 in
theorem assigned_panel_choice (hg : Y.AbVar) :
    ∃ w : l.φ.W.E.total.Lie (Sp.pt (commonEmbedding sel y₀ C).toRingHom),
      l.φ.W.E.total.exp (Sp.pt (commonEmbedding sel y₀ C).toRingHom) w =
        pointAt f.π.toProjector (commonEmbedding sel y₀ C) l.φ.W a.root ∧
      ∃ L : ContinuousMap J.Mark (E₀.total.Lie (AbelianPanel.base J)),
        (∀ t', E₀.total.exp (AbelianPanel.base J) (L t') = AbelianPanel.atMark E₀.total Z t') ∧
        L t₀ = β.d e₀ ((2 ^ (j + r.level i) : ℕ) • w) := by
  let ψ := commonEmbedding sel y₀ C
  obtain ⟨w, hw⟩ := l.φ.W.E.exp_surjective
    ((model_abVar (target f.π.toProjector)).toGood.exp_surjective (Sp.pt ψ.toRingHom))
    (pointAt f.π.toProjector ψ l.φ.W a.root)
  have hp := assigned_panel_endpoint sel y₀ C T₀ a P hv E₀ β e₀ f₀ hf₀ Z hz t₀ mark
  obtain ⟨L, hL, cal⟩ := AbelianPanel.common_lift E₀ Z hg t₀ l.φ.W β e₀
    (2 ^ (j + r.level i)) w (by rw [hw]; exact hp)
  exact ⟨w, hw, L, hL, cal⟩

set_option maxHeartbeats 400000 in
theorem outcome_logs_at (ha : Assigned C T₀ M a) (hM : M ≠ 0) (ht : M • T₀ = 0)
    (w : l.φ.W.E.total.Lie (Sp.pt (commonEmbedding sel y₀ C).toRingHom))
    (hw : l.φ.W.E.total.exp (Sp.pt (commonEmbedding sel y₀ C).toRingHom) w =
      pointAt f.π.toProjector (commonEmbedding sel y₀ C) l.φ.W a.root) :
        ∀ v' : Trace.Space f.π.a ≃ₗ[ℂ] (model f.π.A).Lie (Vertical.base f.π.F ℂ),
          ∃ logs : OutcomeLogs sel y₀ C T₀ M a v',
            (targetGroup f.π.toProjector).d (at_ground f.π.toProjector (commonEmbedding sel y₀ C))
              (l.φ.W.E.p.d (Sp.pt (commonEmbedding sel y₀ C).toRingHom) w) = v' logs.rootLog := by
  intro v'
  obtain ⟨logs⟩ := outcome_logs sel y₀ C T₀ M a v' ha hM ht
  obtain ⟨logs', hp', _⟩ := assigned_common_log sel y₀ C T₀ M a v' logs w hw
  exact ⟨logs', hp'⟩

include hz mark in
set_option maxHeartbeats 400000 in
/-- Choose the logarithm before obtaining the holomorphic projection.
Every later choice of coordinates admits a compatible family of paths. -/
theorem assigned_panel_lift (hg : Y.AbVar) (ha : Assigned C T₀ M a)
    (hM : M ≠ 0) (ht : M • T₀ = 0) :
    ∃ w : l.φ.W.E.total.Lie (Sp.pt (commonEmbedding sel y₀ C).toRingHom),
      l.φ.W.E.total.exp (Sp.pt (commonEmbedding sel y₀ C).toRingHom) w =
        pointAt f.π.toProjector (commonEmbedding sel y₀ C) l.φ.W a.root ∧
      ∃ L : ContinuousMap J.Mark (E₀.total.Lie (AbelianPanel.base J)),
        (∀ t', E₀.total.exp (AbelianPanel.base J) (L t') = AbelianPanel.atMark E₀.total Z t') ∧
        L t₀ = β.d e₀ ((2 ^ (j + r.level i) : ℕ) • w) ∧
        ∀ v' : Trace.Space f.π.a ≃ₗ[ℂ] (model f.π.A).Lie (Vertical.base f.π.F ℂ),
          ∃ logs : OutcomeLogs sel y₀ C T₀ M a v',
            (targetGroup f.π.toProjector).d (at_ground f.π.toProjector (commonEmbedding sel y₀ C))
              (l.φ.W.E.p.d (Sp.pt (commonEmbedding sel y₀ C).toRingHom) w) = v' logs.rootLog := by
  obtain ⟨w, hw, L, hL, cal⟩ :=
    assigned_panel_choice sel y₀ C T₀ a P hv E₀ β e₀ f₀ hf₀ Z hz t₀ mark hg
  exact ⟨w, hw, L, hL, cal, outcome_logs_at sel y₀ C T₀ M a ha hM ht w hw⟩

end SectionConjecture.LogBound.MarkedLimits
