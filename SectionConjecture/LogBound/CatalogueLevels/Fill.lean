import SectionConjecture.LogBound.CatalogueLevels.Base

/-!
# Installing the three kinds of tests at every precision

Theorem 19.1. The centres precede the construction of each finite catalogue.
-/

namespace SectionConjecture.LogBound.CatalogueLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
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

open ThermalSamples RowExtension MarkedCatalogue
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {g : Frame D} {M : ℕ}
  {place : Reverse.Place p}
  (A : SmallDivision.Patch T ℂ_[p]) (H : D.ListOnOpen z α K e) (R : ℕ) (pair : Pair p Y)

/-- A single set of ordinary centres for the frame estimates and
for the predicate on the signed catalogue. In particular a reference
to a particular centre in Q is preserved under selection. -/
def Certified {F : Prescription D} (v : Level r E B t d Y F i)
    (H : D.ListOnOpen z α K e) (R : ℕ) (ε : ℝ) (pair : Pair p Y)
    (Q : (∀ a : v.pkt.Label, Centre v.pkt a H) → Prop) : Prop :=
  Equipped v pair ∧ ∃ C, Q C ∧ OrdinaryLevels.Present v C R ∧
    ∀ (sel : ℕ → ℕ) (o : (v.stage.T.retain sel).experiment.Outcome),
      ∀ a s₀, r.window.admits a s₀ →
        Frames (C (v.basePoint sel o).2.1) R (v.basePoint sel o).2.2.1
          (Real.exp (ε * (r.round.k i : ℝ) ^ s₀))

/-- Choose centres over the given packet and validate the three
families of tests on a single law. The condition on the experiments
can refer to their actual catalogues at every threshold. -/
theorem fill (M : ℕ)
    (hs : A.ball.s ⊆ B.s) (hr : B.r ≤ A.ball.r) (hw : g.want.W ⊆ MarkedJets.domain H)
    (he : e ≤ C₁)
    (hc : Module.finrank ℚ f.π.F * (2 * amount r H R he) ≤
      g.format.env.F * g.format.env.C ^ 2)
    {ε : ℝ} (hε : 0 < ε)
    (Q : ∀ i, ∀ v : Level r E B t d Y (extendFrame (extendFrame g 1) M).plan i,
      (∀ a : v.pkt.Label, Centre v.pkt a H) → Prop)
    (h : let _ := place.valuation
         ∀ᶠ i in atTop, MarkedLimits.Accurate r D g.format.watch i →
           ∀ P : Packet r E D B g.want.W t i g.work.w.q,
           ∀ C : ∀ a : P.Label, Centre P a H,
           ∃ z : Content g d Y P, Checks z.cloud place.phases g.format.env ∧
             ∃ b : Bundle z.level C R pair place.phases M, Q i b.level C) :
    Fill r E B t d Y place (extendFrame (extendFrame g 1) M)
      (fun i v => Certified v H R ε pair (Q i v)) := by
  let _ := place.valuation
  filter_upwards [h, OrdinaryLevels.uniform r H R hε] with i hi hu ha P
  obtain ⟨C⟩ := centres P H A hs hr hw
  obtain ⟨z, hz, b, hb⟩ := hi ha P C
  exact ⟨⟨z.v, b.level.cloud, b.level.reports⟩, b.checks he hc hz,
    b.equipped, C, hb, b.present, hu b.level C b.present⟩

end
end SectionConjecture.LogBound.CatalogueLevels
