import SectionConjecture.LogBound.OrdinaryLevels.Present

/-!
# Installing the ordinary test on a selected packet

Section 17.3. Append the single test with the coefficient and scale dependence already paid.
-/

namespace SectionConjecture.LogBound.OrdinaryLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres MarkedAgreement PriceRows Scales
attribute [local instance] Minors.field Minors.number Minors.finite labels_finite
variable [Finite σ] [Finite ρ]
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability


variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection OrdinarySamples

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowExtension
variable {g : Frame D} (v : Level r E B t d Y g.plan i)
  (C : ∀ a : v.pkt.Label, Centre v.pkt a H) (R : ℕ)

/-- One test for all centres, entries and minors. -/
def extra : Extras v 1 := fun n _ _ =>
  v.pkt.ordinaryRow g.work.w d v.params Y (fun a => ordinary (C a) R) n

/-- The ordinary test is now present at every replica and mesh. -/
theorem present : Present (extend v (extra v C R)) C R :=
  fun n j => ⟨Fin.natAdd g.format.count 0, right v.cloud (extra v C R) n j 0⟩

/-- Charge this additional row, without altering the budget and
without fixing any allowed loss exponent. -/
theorem additional [HasFullValueGroup] (pool : Fountain p)
    (he : e ≤ C₁)
    (hc : Module.finrank ℚ f.π.F * (2 * amount r H R he) ≤
      g.format.env.F * g.format.env.C ^ 2) :
    Additional (extra v C R) pool g.format.env := by
  have hu : 0 < r.window.upper := div_pos r.window.gamma.1 (by norm_num)
  have hd : 0 < r.window.δ := div_pos r.window.positive (by norm_num)
  have h : r.window.admits r.window.upper (1 - r.window.δ) :=
    ⟨⟨by unfold Band.lower; linarith, le_rfl⟩, ⟨le_rfl, by linarith⟩⟩
  exact fun j _ => ⟨0, Eventually.of_forall fun n => ⟨_, _, h,
    priced g.work.w v.pkt d v.params Y C R pool g.format.env he 0 _ (by linarith) n j hc⟩⟩

end
end SectionConjecture.LogBound.OrdinaryLevels
