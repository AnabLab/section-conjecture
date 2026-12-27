import SectionConjecture.LogBound.MarkedLimits.Schedule
import SectionConjecture.LogBound.Scales.PriceList
import SectionConjecture.LogBound.TorusLevels.Squares

/-!
# Retained price entries on the actual torus schedule

Sections 13 and 23.8. Verification transports the parameter list of
each packet unchanged. The original list depth goes to infinity on
every schedule, so no further selection of levels is needed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels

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
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  {L : RationalRows.ListBound H (F.slots ρ f.π.a)} {hv : V.Fits B}
  [Finite σ] [Finite ρ] [Finite τ]
attribute [local instance] TorusSamples.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability


variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
local instance retainedPricesLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

namespace ListData

variable {U : Opens D} {u₀ : Working U} (b₀ : ListData r E B t d place pair L hv he u₀)

/-- Every sufficiently late accurate packet has the weights for the
alternatives at depth n. No relation between the two angular dimensions
and the list of levels is required. -/
def ListsPowers (n : ℕ) : Prop :=
  ∀ i, b₀.threshold ≤ i → Accurate r D b₀.watch i →
    ∀ p : Packet r E D B U.W t i u₀.w.q,
      (b₀.params i p).ListsPowers r.window.toBand n (r.round.k i)

/-- Build the parameter list before the cloud index. The dimensions can
still depend on the actual packet. -/
theorem listsPowers_of_parameters (n : ℕ) (ht : Rounded.start n ≤ b₀.threshold)
    (hp : ∀ i, b₀.threshold ≤ i → Accurate r D b₀.watch i →
      ∀ p : Packet r E D B U.W t i u₀.w.q, ∃ x y : ℕ,
        b₀.params i p = r.round.parameters r.window.toBand n i x y) :
    b₀.ListsPowers n := by
  intro i hi ha p
  obtain ⟨x, y, he⟩ := hp i hi ha p
  rw [he]
  exact Rounded.parameters_spec (ht.trans hi)

variable {b₀}

/-- The price labels on an issued level are the ones installed in its
packet before selection. -/
theorem ListsPowers.verified {n : ℕ} (hb : b₀.ListsPowers n)
    {v : Level r E B t d Y b₀.frame.plan i} (h : b₀.Verified i v) :
    v.params.ListsPowers r.window.toBand n (r.round.k i) := by
  obtain ⟨-, C, ⟨hp, ⟨ht, hw, -⟩, -⟩, -⟩ := h
  rw [hp]
  exact hb i ht hw v.pkt

end ListData

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}
  {P : ∀ j, ListData r E B t d place pair L hv he (w j)}

open Construction

/-- The exact arithmetic weights of all entries at the retained level.
The exponent is applied to the square of the schedule scale. -/
theorem retained_powers (q : Selected P) {ha : r.Affine} {z₀ : Regime}
    {sel : ℕ → ℕ → ℕ → ℕ}
    (u : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
    (hP : ∀ n, (P n).ListsPowers n) (j : ℕ) :
    (retained u j).params.ListsPowers r.window.toBand (u.depth (j + 2))
      ((Register.schedule u r.round).scale j ^ 2) := by
  rw [← RowAssembly.Lists.scale u j]
  exact (hP _).verified (q.satisfies _ _ _)

/-- The availability hypothesis for the diagonal choice of rational
exponents on the given free ultrafilter. This concerns the temperature
entries. Other physical tests on the alternatives can be intersected
with this event, one fixed triple at a time. -/
theorem retained_modes (q : Selected P) {ha : r.Affine} {z₀ : Regime}
    {sel : ℕ → ℕ → ℕ → ℕ}
    (u : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
    (hP : ∀ n, (P n).ListsPowers n) {l : Filter ℕ} (hl : l ≤ atTop)
    (a s₀ : ℚ) (h : r.window.admits a s₀) (m : ℕ) :
    ∀ᶠ j in l, (retained u j).params.HasMode r.window.toBand (u.depth (j + 2))
      ((Register.schedule u r.round).scale j ^ 2) a s₀ m := by
  have hs := (MarkedLimits.depths u).mono_left hl
  filter_upwards [hs.eventually (r.window.toBand.eventual_alternative h m)] with j hj
  exact (retained_powers q u hP j).hasMode hj

end
end SectionConjecture.LogBound.TorusLevels
