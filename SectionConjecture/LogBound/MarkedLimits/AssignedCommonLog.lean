import SectionConjecture.LogBound.MarkedLimits.AssignedHorizontal
import SectionConjecture.LogBound.TorusLevels.AssignedRows

/-!
# The actual assigned path at a prescribed logarithm of its full root

The full division point fixes all shorter exponential readings.
Choose its logarithm in the adapted Lie coordinates, keeping the old
arc, numerator and lower entries in every path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusSamples.Reserved.Paths

def withCommon {h : ℕ} (p : Paths h) (z : Fin (h / 2) → ℂ) : Paths h where
  basis := p.basis
  log b := if b then p.log true else z
  lower := p.lower
  multiple := p.multiple
  nonzero := p.nonzero
  numerator := p.numerator
  period := p.period

end SectionConjecture.LogBound.TorusSamples.Reserved.Paths

namespace SectionConjecture.LogBound.MarkedLimits

open JointPlan.Centres.PeriodMarking

def BoxLogs.withCommon {g N M : ℕ} {B : Trace.Basis g}
    {reads : Trace.Space g → Trace.Space g → Prop} (logs : BoxLogs g N M B reads)
    (z : Trace.Space g) (hz : reads z logs.arcLog) : BoxLogs g N M B reads where
  rootLog := z
  arcLog := logs.arcLog
  values := hz
  path B₀ lower := (logs.path B₀ lower).withCommon (logFromBox (N • z))
  spec B₀ lower := by
    have h := logs.spec B₀ lower
    exact ⟨h.1, h.2.1, rfl, h.2.2.2⟩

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

private theorem same_multiple {G H I : Type} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup I] (f : G →+ H) (g : H →+ I) {x y : G} (h : g (f x) = g (f y))
    (n : ℕ) : g (f (n • x)) = g (f (n • y)) := by
  rw [map_nsmul, map_nsmul, map_nsmul, map_nsmul, h]

set_option maxHeartbeats 400000 in
/-- Any chosen logarithm of the given long root is compatible with
all readings. This can be applied after obtaining the projection of the
adapted basis, even when the original lift preceded that choice. -/
theorem assigned_common_log (logs : OutcomeLogs sel y₀ C T₀ M a v)
    (w : l.φ.W.E.total.Lie (Sp.pt (commonEmbedding sel y₀ C).toRingHom))
    (hw : l.φ.W.E.total.exp (Sp.pt (commonEmbedding sel y₀ C).toRingHom) w =
      pointAt f.π.toProjector (commonEmbedding sel y₀ C) l.φ.W a.root) :
    ∃ logs' : OutcomeLogs sel y₀ C T₀ M a v,
      (targetGroup f.π.toProjector).d (at_ground f.π.toProjector (commonEmbedding sel y₀ C))
        (l.φ.W.E.p.d (Sp.pt (commonEmbedding sel y₀ C).toRingHom) w) = v logs'.rootLog ∧
      logs'.arcLog = logs.arcLog ∧
      ∀ B₀ lower, (logs'.path B₀ lower).numerator = (logs.path B₀ lower).numerator := by
  let ψ := commonEmbedding sel y₀ C
  let z := v.symm ((targetGroup f.π.toProjector).d (at_ground f.π.toProjector ψ)
    (l.φ.W.E.p.d (Sp.pt ψ.toRingHom) w))
  have hz : (model f.π.A).exp (Vertical.base f.π.F ℂ) (v z) =
      points f.π.A ℂ (f.π.A.map ψ (proj f.π.toProjector l.φ.W.family a.root)) := by
    dsimp only [z]
    rw [v.apply_symm_apply, ← AGp.Cart.pt_exp, ← AGp.pt_exp, hw, over_project]
  have he (n : ℕ) : (model f.π.A).exp (Vertical.base f.π.F ℂ) (v (n • z)) =
      (model f.π.A).exp (Vertical.base f.π.F ℂ) (v (n • logs.rootLog)) :=
    same_multiple v.toLinearMap.toAddMonoidHom (model f.π.A |>.exp (Vertical.base f.π.F ℂ))
      (hz.trans logs.values.1.symm) n
  refine ⟨logs.withCommon z ⟨hz, (he _).trans logs.values.2.1,
    (he _).trans logs.values.2.2.1, logs.values.2.2.2⟩, ?_, rfl, fun _ _ => rfl⟩
  exact (v.apply_symm_apply _).symm

end SectionConjecture.LogBound.MarkedLimits
