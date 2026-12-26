import SectionConjecture.LogBound.CatalogueLevels.RealizedLayer
import SectionConjecture.LogBound.TorusLevels.PricePlan
import SectionConjecture.LogBound.TorusLevels.ReceiverOrder

/-!
# Prescribed prices and geometry on the selected schedules

Sections 13, 17, 19 and 23.8, Proof-PrescribedRows §§1, 5, 9
and Proof-Selection §§4–7. The list depth can grow at any rate.
Each retained exponent and mode must be present in the actual
packet, and the realization must use that same schedule.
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
local instance pricedSchedulesLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance pricedSchedulesDigit : Digit := ⟨2, Nat.prime_two⟩
local instance pricedSchedulesArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

/-- The sequence of catalogues at the shrinking opens. The
depth controls denominator and mode exhaustion, independently
of the watch sets, tolerances and individual delays. -/
structure PriceSequence (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
    (B : Disk l.T ℂ_[p]) (t d : ℕ) (place : Reverse.Place p) (pair : Pair p Y)
    (L : RationalRows.ListBound H (F.slots ρ f.π.a)) (hv : V.Fits B)
    (he : A.rate.exponent + A.exponent ≤ C₁) (w : ∀ j, Working (O j)) where
  plans : ∀ j, PricePlan r E B t (w j)
  grows : Tendsto (fun j => (plans j).depth) atTop atTop
  catalogue : ∀ j, (plans j).Catalogue L hv place pair he d
  /-- A function of the successful draw, installed before selection.
  At H the negative receiver order can depend on the image of the
  marked lifts at the actual receiver embedding (trchoice 406–421). -/
  matching : ∀ j, ((plans j).list (catalogue j)).Matching

namespace PriceSequence

variable (g : PriceSequence r E B t d place pair L hv he w)

/-- Install the actual priced tables and their readings at success. -/
def data (j : ℕ) : ListData r E B t d place pair L hv he (w j) :=
  ((g.plans j).list (g.catalogue j)).matched (g.matching j)

variable (q : Selected g.data) {ha : r.Affine} {z₀ : Regime}
  {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)

/-- The required label for a rational pair and a mode in the very
level that produced the schedule. -/
def Listed (i : ℕ) (a s : ℚ) (m : ℕ) : Prop :=
  (retained u₀ i).params.HasMode r.window.toBand (g.plans (u₀.depth (i + 2))).depth
    ((Register.schedule u₀ r.round).scale i ^ 2) a s m

/-- Retention at the actual list depth. There is no requirement that
the depth equal the open index, even for the first few opens. -/
theorem available {l : Filter ℕ} (hl : l ≤ atTop) (a s : ℚ) (h : r.window.admits a s) (m : ℕ) :
    ∀ᶠ i in l, g.Listed q u₀ i a s m := by
  have hs := (g.grows.comp (MarkedLimits.depths u₀)).mono_left hl
  filter_upwards [hs.eventually (r.window.toBand.eventual_alternative h m)] with j hj
  unfold Listed
  rw [← RowAssembly.Lists.scale u₀ j]
  have hp : ∀ i, (g.data i).ListsPowers (g.plans i).depth :=
    fun i => (g.plans i).list_powers (g.catalogue i)
  exact ((hp _).verified (q.satisfies _ _ _)).hasMode hj

variable {S : MarkedWires.Shape} {width δ Bc : ℝ} {R₀ t₀ : ℕ} {g q u₀}

/-- What remains of the joint construction on one selected schedule.
The exceptional sets and the extra availability requirements are
chosen on the marked layer. The predicate `ready` can include further
per-level restrictions in addition to the actual catalogue weights.
The implication requires no stage regularity at arbitrary exponents. -/
def Realizes (g : PriceSequence r E B t d place pair L hv he w) (q : Selected g.data)
    {ha : r.Affine} {z₀ : Regime} {sel : ℕ → ℕ → ℕ → ℕ}
    (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
    (S : MarkedWires.Shape) (width : ℝ) (R₀ t₀ : ℕ) (δ Bc : ℝ) : Prop :=
  ∃ (N l₀ : ℕ) (y : PhysicalLayer u₀ N l₀) (E₀ : Set ℝ) (A₀ : ℝ → Set ℝ)
    (ready : ℕ → ℚ → ℚ → ℕ → Prop),
    E₀.Countable ∧ (∀ s, (A₀ s).Countable) ∧
    (∀ a s : ℚ, r.window.admits a s → ∀ m, ∀ᶠ i in y.L.toFilter, ready i a s m) ∧
    ∀ s ∈ Active.interval r.window.toBand, s ∉ E₀ →
      ∀ a ∈ Set.Ioo r.window.lower r.window.upper, a ∉ A₀ s →
      ∀ v : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L
        (fun i a s m => g.Listed q u₀ i a s m ∧ ready i a s m) a s,
        y.g.Readings (Register.retained u₀ r.round) r.window.toBand S (2 * f.π.a) d R₀ t₀
          width r.window.lambda₀ (fun i => (v.σ i : ℝ)) →
        y.Realized S width R₀ t₀ δ Bc (fun i => (v.σ i : ℝ))

/-- The same level parameters survive selection and the diagonal
choice of the two exponents. -/
theorem Realizes.central (h : g.Realizes q u₀ S width R₀ t₀ δ Bc) (hδ : 0 < δ)
    (hB : JointPlan.Frame.distanceCap S width r.window.lambda₀ t₀ ≤ Bc)
    (he : z₀.ε ≤ Book.accuracy (PassiveWindows.allowance (δ / 100) Bc / 4 / 2)
      (5 * Request.count (2 * f.π.a) d)) :
    Nonempty (CentralFrame u₀ S width r.window.lambda₀ R₀ t₀ δ) := by
  obtain ⟨N, l₀, y, E₀, A₀, ready, hE, hA, hr, h⟩ := h
  have hh : ∀ a s : ℚ, r.window.admits a s → ∀ m,
      ∀ᶠ i in y.L.toFilter, g.Listed q u₀ i a s m ∧ ready i a s m :=
    fun a s has m => (g.available q u₀ y.free a s has m).and (hr a s has m)
  obtain ⟨s, hs, hse, a, ha, hae, v, hm⟩ := y.exponents S width R₀ t₀ hE hA hh
  obtain ⟨frame, L, hg, hl⟩ := h s hs hse a ha hae v hm
  exact hg.central hm hδ hB he hl

end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
