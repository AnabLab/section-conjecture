import SectionConjecture.LogBound.OrdinarySamples.Frames
import SectionConjecture.LogBound.OrdinarySamples.Envelope
import SectionConjecture.LogBound.CostedLists.Rows

/-!
# The ordinary test in the costed list

Sections 17.3 and 23.8. Charge the actual test once on each unconditioned draw.
-/

namespace SectionConjecture.LogBound.OrdinarySamples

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
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (Y : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists

variable (C : ∀ a : P.Label, Centre P a H) (R : ℕ)

/-- The price chosen before any of the labelled lists or
rotation experiments in §17.3. -/
def amount (r : Stages f C₁) (H : D.ListOnOpen z α K e) (R : ℕ) (he : e ≤ C₁) :=
  (cost r he H R).choose

omit [NumberField f.π.F] [Algebra f.π.F ℂ] in
/-- The charge is nonnegative, even in the empty case. -/
theorem amount_nonneg (r : Stages f C₁) (H : D.ListOnOpen z α K e) (R : ℕ) (he : e ≤ C₁) :
    0 ≤ amount r H R he := (cost r he H R).choose_spec.1

/-- The scalar test on the actual joint draw belongs to the
priced rows. The two constants in the budget are the only
constraints and precede the choice of a loss exponent. -/
theorem priced [HasFullValueGroup] (pool : Fountain p) (env : Envelope)
    (he : e ≤ C₁) (M a₀ : ℝ) {s₀ : ℝ} (hs : s₀ ≤ 1) (n j : ℕ)
    (hc : Module.finrank ℚ f.π.F * (2 * amount r H R he) ≤ env.F * env.C ^ 2) :
    CostedLists.Priced w P d v Y pool env M a₀ s₀ n j
      (P.ordinaryRow w d v Y (fun a => ordinary (C a) R) n) :=
  CostedLists.Priced.minors _ (amount_nonneg r H R he)
    (fun a => (cost r he H R).choose_spec.2 (C a))
    (scalar env P.size.le hs hc)

/-- On the successful event, recover the reading with the actual
complex embedding and the actual sampled label. -/
theorem selected {n : ℕ} {x : v.Point p P.Label (Request (2 * f.π.a) d) n}
    (hx : (P.ordinaryRow w d v Y (fun a => ordinary (C a) R) n).cost x < 1) :
    Passed (C x.1.1.2.1) R x.1.1.2.2.1 :=
  passed _ _ _ (P.ordinary_success w d v Y (fun a => ordinary (C a) R) hx)

end
end SectionConjecture.LogBound.OrdinarySamples
