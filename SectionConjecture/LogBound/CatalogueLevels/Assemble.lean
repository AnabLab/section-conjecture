import SectionConjecture.LogBound.CatalogueLevels.Initial
import SectionConjecture.LogBound.CatalogueLevels.Raw

/-!
# One simultaneous list on every sufficiently late packet

Section 23.8 and Theorem 19.1. Keep the full parameter family and all observations matched to the ordinary centres.
-/

namespace SectionConjecture.LogBound.CatalogueLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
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


variable {g : Frame D} {M : ℕ} {place : Reverse.Place p}
  (A : SmallDivision.Patch T ℂ_[p]) (H : D.ListOnOpen z α K e) (R : ℕ) (pair : Pair p Y)

/-- Turn just the signed programs, their moving-test bounds and
a table of observations into the simultaneous arithmetic tests.
All retained identities are on the very same experiment and the
chosen centres, before any thinning of the mesh. -/
theorem assemble {env : Envelope} (h₀ : g.format.count = 0)
    (hs : A.ball.s ⊆ B.s) (hr : B.r ≤ A.ball.r) (hw : g.want.W ⊆ MarkedJets.domain H)
    (he : e ≤ C₁)
    (henv : g.format.env = allowance env (Module.finrank ℚ f.π.F) (amount r H R he))
    {ε : ℝ} (hε : 0 < ε)
    (params : ∀ i, Packet r E D B g.want.W t i g.work.w.q → Parameters)
    (Q : ∀ i, ∀ v : Level r E B t d Y (extendFrame (extendFrame g 1) M).plan i,
      (∀ a : v.pkt.Label, Centre v.pkt a H) → Prop)
    (h : let _ := place.valuation
         ∀ᶠ i in atTop, MarkedLimits.Accurate r D g.format.watch i →
           ∀ P : Packet r E D B g.want.W t i g.work.w.q,
           ∀ C : ∀ a : P.Label, Centre P a H,
           ∃ z : Raw (emptyContent h₀ P d (params i P) Y).level C R pair place.phases env M,
             Q i (z.bundle henv).level C) :
    Fill r E B t d Y place (extendFrame (extendFrame g 1) M) (fun i v =>
      v.params = params i v.pkt ∧ Certified v H R ε pair (Q i v)) := by
  have hc : Module.finrank ℚ f.π.F * (2 * amount r H R he) ≤
      g.format.env.F * g.format.env.C ^ 2 := by
    rw [henv]
    exact enough env (Nat.cast_nonneg _) _
  let _ := place.valuation
  have hf := fill (r := r) (place := place) A H R pair M hs hr hw he hc hε
    (fun i v C => v.params = params i v.pkt ∧ Q i v C) (by
    filter_upwards [h] with i hi ha P C
    obtain ⟨z, hz⟩ := hi ha P C
    exact ⟨_, empty_checks h₀ P d (params i P) Y _, z.bundle henv, rfl, hz⟩)
  filter_upwards [hf] with i hi ha P
  obtain ⟨z, hz, ht, C, ⟨hp, hq⟩, hC⟩ := hi ha P
  exact ⟨z, hz, hp, ht, C, hq, hC⟩

end
end SectionConjecture.LogBound.CatalogueLevels
