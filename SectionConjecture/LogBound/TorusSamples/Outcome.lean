import SectionConjecture.LogBound.TorusSamples.Row
import SectionConjecture.LogBound.OrdinaryLevels.Present

/-!
# A uniform frame test on all retained outcomes

Section 17.3. The additional graph row reads the common part
of an outcome. Passing at any origin suffices.
-/

namespace SectionConjecture.LogBound.TorusSamples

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

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  (L : RationalRows.ListBound H (F.slots ρ f.π.a)) (hv : V.Fits B)
  [Finite σ] [Finite ρ] [Finite τ]
attribute [local instance] finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability


variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection

variable {d : ℕ} {Y : Roof qbar Set.univ}


variable {Z : Prescription D} (v : Level r E B t d Y Z i)
  (C : ∀ a : v.pkt.Label, Centre v.pkt a H) (R : ℕ)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Read an arbitrary scalar catalogue at the common embedding.
One accepted replica suffices for the entire test. -/
theorem read (M : v.pkt.Label → Minors)
    (h : ∀ n j, ∃ b, v.cloud.rows n j b = v.pkt.ordinaryRow Z.w d v.params Y M n)
    (sel : ℕ → ℕ) (o : (v.stage.T.retain sel).experiment.Outcome) :
    let b := (v.basePoint sel o).2
    ∀ a, |Real.log ‖b.2.1 ((M b.1).ι ((M b.1).val a))‖| < Packet.cutoff r i := by
  obtain ⟨j, hj⟩ := o.often.exists
  obtain ⟨a, ha⟩ := (o.origin hj).exists
  obtain ⟨b, hb⟩ := h (sel (o.index a)) j
  have hs := (v.accepted sel o ha).2.2 b
  rw [hb] at hs
  exact v.pkt.ordinary_success Z.w d v.params Y M hs

/-- The extra scalar test is read at every mesh and replica,
irrespective of which slot it occupies in the final list. -/
def Present : Prop :=
  ∀ n j, ∃ b, v.cloud.rows n j b =
    v.pkt.ordinaryRow Z.w d v.params Y (fun a => test L hv (C a) R) n

/-- Read the enlarged matrix test without changing the label
or the complex embedding of this outcome. -/
theorem pass (h : Present L hv v C R) (sel : ℕ → ℕ)
    (o : (v.stage.T.retain sel).experiment.Outcome) :
    Passed L hv (C (v.basePoint sel o).2.1) R (v.basePoint sel o).2.2.1 :=
  passed _ _ _ _ _ (read v (fun a => test L hv (C a) R) h sel o)

/-- Keep the estimates on every retained experiment. The
threshold precedes the choice of the experiment and of both
exponents. -/
theorem uniform (r : Stages f C₁) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ {E : IntermediateField f.π.F ℂ_[p]} {B : Disk l.T ℂ_[p]}
      {t d : ℕ} {Y : Roof qbar Set.univ} {Z : Prescription D}
      (hv : V.Fits B) (v : Level r E B t d Y Z i) (C : ∀ a : v.pkt.Label, Centre v.pkt a H),
      Present L hv v C R → ∀ (sel : ℕ → ℕ) (o : (v.stage.T.retain sel).experiment.Outcome),
        ∀ a s₀, r.window.admits a s₀ →
          Frames L hv (C (v.basePoint sel o).2.1) R (v.basePoint sel o).2.2.1
            (Real.exp (ε * (r.round.k i : ℝ) ^ s₀)) := by
  filter_upwards [frames L R r hε] with i hi
  exact fun hv v C h sel o => hi hv _ _ (pass L hv v C R h sel o)

end
end SectionConjecture.LogBound.TorusSamples
