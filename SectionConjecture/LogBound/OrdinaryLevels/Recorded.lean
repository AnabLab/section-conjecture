import SectionConjecture.LogBound.OrdinaryLevels.Uniform

/-!
# Recording the frame estimate before selecting a sequence

Section 23.8. The tolerance is fixed at each depth, and the threshold can depend on the depth.
-/

namespace SectionConjecture.LogBound.OrdinaryLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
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



variable {F : Prescription D} (v : Level r E B t d Y F i) (R : ℕ) (ε : ℝ)

/-- One family of centres, fixed before every outcome on the
level, with a frame estimate for the actual retained embeddings. -/
def Recorded (H : D.ListOnOpen z α K e) : Prop :=
  ∃ C : ∀ a : v.pkt.Label, Centre v.pkt a H,
    Present v C R ∧ ∀ (sel : ℕ → ℕ) (o : (v.stage.T.retain sel).experiment.Outcome),
      ∀ a s₀, r.window.admits a s₀ →
        Frames (C (v.basePoint sel o).2.1) R (v.basePoint sel o).2.2.1
          (Real.exp (ε * (r.round.k i : ℝ) ^ s₀))

omit [IsAlgClosed k] in
/-- Impose the frame estimate at the fixed list precision on
all sufficiently late packets. Nothing in this step depends on
the choice of the cloud or of a subsequence. -/
theorem record {g : Frame D} {place : Reverse.Place p}
    (H : D.ListOnOpen z α K e) (hε : 0 < ε)
    (Q : ∀ i, Level r E B t d Y g.plan i → Prop)
    (h : Fill r E B t d Y place g (fun i v =>
      (∃ C : ∀ a : v.pkt.Label, Centre v.pkt a H, Present v C R) ∧ Q i v)) :
    Fill r E B t d Y place g (fun i v => Recorded v R ε H ∧ Q i v) := by
  let _ := place.valuation
  filter_upwards [h, uniform r H R hε] with i hi hi' ha P
  obtain ⟨z, hz, ⟨C, hC⟩, hQ⟩ := hi ha P
  exact ⟨z, hz, ⟨C, hC, hi' z.level C hC⟩, hQ⟩

end
end SectionConjecture.LogBound.OrdinaryLevels
