import SectionConjecture.LogBound.MarkedCatalogue.GateDepths
import SectionConjecture.LogBound.TorusLevels.PacketCounts

/-!
# The common and H gates at the prescribed prices

Trchoice 348–360, 396–405 and Proof-PrescribedRows §§3, 6–8.
Each address has one common or lead block and, for H, one internal
block. The two H blocks use the same order and strike. Choose their
price, temperature, exponent, format and rate from the packet.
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

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
variable {d : ℕ} {Y : Roof qbar Set.univ}
open RowAssembly.Lists
namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

open Construction ProgramModes

variable (hi : g.threshold ≤ i) {z : Regime}
  (V : Calendars r.window.toBand g.depth (r.round.k i) z)
  (T : ProgramTerms (2 * f.π.a) d g.Active)

open SignedSamples
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

namespace packetCounts

variable {g P hi V T} {n j : ℕ}

/-- Numerical part of the trace support at every raw index, even
before the eventual offset estimates start. -/
theorem windows (hn : (g.packetCounts P hi V T).start j ≤ n)
    (ν : Request (2 * f.π.a) d) (y : g.Active) (b : LogBound.Test) :
    ((g.packetCounts P hi V T).price n j ν y b : ℝ) ≤
      T.limit * (2 * z.lo / z.hi) *
        (r.round.k i / (r.round.k i : ℝ) ^ y.1.exponent) ^ 2 := by
  have hw := (V y.1).square_le ((ready hn).2.2 y.1).2
  change (((T.rows n j ν y b : ℕ) * (((V y.1).raw j).window n : ℕ) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul, mul_assoc (T.limit : ℝ)]
  exact mul_le_mul (Nat.cast_le.mpr (T.rows_le n j ν y b)) hw (by positivity) (by positivity)

end packetCounts

/-- Alphabet, marked lifts and count of a block at a table address. -/
abbrev BlockAt (n j : ℕ) (e : (g.packetCounts P hi V T).Key P j) :=
  GateBlock.AtPrice (P.two w.w) n j ((g.packetCounts P hi V T).len n j e.ν e.alt)
    ((g.params i P).ordinary + (g.params i P).privateDim) g.cutoff g.env
    (T.rows n j e.ν e.alt e.test)

/-- Unsigned blocks with the preassigned row counts. The rate
used for the pointwise lead estimate is also the one paid by the
dyadic orders. -/
structure PacketBlocks where
  main : ∀ n j, (g.packetCounts P hi V T).start j ≤ n →
    ∀ e : (g.packetCounts P hi V T).Key P j, P.Label → g.BlockAt P hi V T n j e
  internal : ∀ n j, (g.packetCounts P hi V T).start j ≤ n →
    ∀ e : (g.packetCounts P hi V T).Key P j, e.test = .H → P.Label → g.BlockAt P hi V T n j e
  growth : ℝ
  one : 1 ≤ growth
  logarithm : 5 * growth ≤ g.env.C * (1 + Real.log (r.round.k i)) ^ g.env.degree
  fee : 5 * (T.limit * (2 * z.lo / z.hi)) ≤ g.allowance * g.env.F

namespace PacketBlocks

variable {g P hi V T} (b : g.PacketBlocks P hi V T)
  {n j : ℕ} (hn : (g.packetCounts P hi V T).start j ≤ n)
  (e : (g.packetCounts P hi V T).Key P j)

def arc (he : e.test = .H) :
    ArcGates w.w P (g.params i P) n j ((g.packetCounts P hi V T).len n j e.ν e.alt)
      g.cutoff e.strike g.allowance where
  first a := (b.main n j hn e a).gates
  second a := (b.internal n j hn e he a).gates
  strike := g.strike_bound P e.strike
  pos := g.allowance_pos
  u := (g.modes P hi).level e.alt.1
  one := ((g.modes P hi).weight e.alt.1.val).2.1
  α := e.alt.1.val.val.1
  σ := e.alt.1.exponent
  admits := e.alt.1.admitted
  count := g.env.F
  large := g.env.one
  rate := 5 * b.growth

/-- Only the marked fibre slices enter this requirement. The
numerical bound in `ArcGates.Supported` follows from the packet. -/
def Covers (Y : Roof qbar Set.univ) (b₀ : TraceBounds f.π.a) : Prop :=
  ∀ n j (hn : (g.packetCounts P hi V T).start j ≤ n)
    (e : (g.packetCounts P hi V T).Key P j) (he : e.test = .H),
    let a := b.arc hn e he
    let W := ((g.packetCounts P hi V T).price n j e.ν e.alt e.test : ℝ)
    ∃ slots : TraceRows.Slots (g.params i P) f.π.a, Covered (w := w.w) (R := Y)
      (a.lead W) (a.internal W) slots b₀.region (b₀.upper * r.round.k i)
        (b₀.lower * (r.round.k i : ℝ) ^ e.alt.1.exponent) b₀.cost

variable {b₀ : TraceBounds f.π.a}

def gates (h : b.Covers Y b₀) : (g.packetCounts P hi V T).Gates P b₀ Y where
  blocks n j hn e _ a := (b.main n j hn e a).gates
  u _ _ _ e _ := (g.modes P hi).level e.alt.1
  one _ _ _ e _ := ((g.modes P hi).weight e.alt.1.val).2.1
  arc _ _ hn e he := b.arc hn e he
  support n j hn e he :=
    ⟨h n j hn e he, _, packetCounts.windows hn e.ν e.alt e.test, b.fee⟩

/-- Shared orders used in each of the three raw budget calculations. -/
def orders : Cutoffs (r.round.k i) (Flags.Amplitude.dyadic e.alt.1.val.val.2.2) n j :=
  (g.modes P hi).cutoffs e.alt.1 (packetCounts.ready hn).2.1 j

/-- The very orders of the packet pay the growth parameter of
the lead calculation. -/
theorem lead_orders (he : e.test = .H) :
    let c := orders hn e
    Orders (r.round.k i) n j ((2 : ℝ) ^ c.moving) ((2 : ℝ) ^ c.taylor)
      (b.arc hn e he).rate :=
  (g.modes P hi).priced e.alt.1 (packetCounts.ready hn).2.1 j b.one

/-- The pointwise size at every H address before the loss bound
is chosen, with the same fee as the two signed observations. -/
theorem lead_size (he : e.test = .H) :
    let a := b.arc hn e he
    let W := ((g.packetCounts P hi V T).price n j e.ν e.alt e.test : ℝ)
    PriceBounds.Size (r.round.k i) a.σ g.env.F g.env.C g.env.degree a.count
      (normalization g.allowance W) a.rate := by
  have hg := b.one
  exact ⟨zero_le_one.trans g.env.one, le_rfl, zero_le_one.trans (one_normalization _ _),
    packetCounts.normalized g P hi V T j e.ν e.alt e.test hn b.fee,
    mul_nonneg (by norm_num) (zero_le_one.trans hg), b.logarithm⟩

/-- Actual row counts are checked after compiling, including for
the negative internal H observation. -/
theorem weight (a : g.BlockAt P hi V T n j e)
    (l : Fin ((g.packetCounts P hi V T).len n j e.ν e.alt)) :
    let v := a.gates.rows l
    Output.Family.weight v.u v.v (((V e.alt.1).raw j).window n : ℕ) =
      ((g.packetCounts P hi V T).price n j e.ν e.alt e.test : ℝ) :=
  a.weight l _

/-- Choose offsets at a fixed mesh address before the cloud.
The same two constants serve all labels and both H blocks. -/
structure Depths : Prop where
  common : ∀ j (e : (g.packetCounts P hi V T).Key P j), e.test ≠ .H →
    ∃ C₁ C₂ : ℝ, ∀ᶠ n in atTop, ∀ hn : (g.packetCounts P hi V T).start j ≤ n,
      ∀ a, (b.main n j hn e a).block.Ordinary (commonHeight w.w P) e.alt.1.exponent
        b.growth C₁ C₂ (orders hn e)
  arc : ∀ j (e : (g.packetCounts P hi V T).Key P j) (he : e.test = .H),
    ∃ C₁ C₂ : ℝ, ∀ᶠ n in atTop, ∀ hn : (g.packetCounts P hi V T).start j ≤ n,
      (∀ a, (b.main n j hn e a).block.Lead r.window.toBand e.alt.1.val.val.1
        e.alt.1.exponent b.growth C₁ C₂ (orders hn e)) ∧
      (∀ a, (b.internal n j hn e he a).block.Ordinary (commonHeight w.w P)
        e.alt.1.exponent b.growth C₁ C₂ (orders hn e))

/-- Pay both signs of every address. The constants used to pay the
moving budgets are independent of the raw index. -/
theorem prices (h : b.Covers Y b₀) (p : b.Depths) : (b.gates h).Prices := by
  constructor
  · intro j e he
    obtain ⟨C₁, C₂, hC⟩ := p.common j e he
    refine ⟨(g.env.fixedCosts C₁ C₂).offset, ?_⟩
    filter_upwards [hC] with n hl hn
    have hw := packetCounts.normalized g P hi V T j e.ν e.alt e.test hn b.fee
    refine ⟨e.alt.1.exponent, e.alt.1.admitted.2, fun a => ?_⟩
    exact (hl hn a).budget (b.main n j hn e a).size (g.strike_bound P e.strike)
      hw e.alt.1.property b.one b.logarithm (one_le_commonHeight w.w P)
  · intro j e he
    obtain ⟨C₁, C₂, hC⟩ := p.arc j e he
    refine ⟨(g.env.fixedCosts C₁ C₂).offset, ?_⟩
    filter_upwards [hC] with n hl hn
    have hw := packetCounts.normalized g P hi V T j e.ν e.alt e.test hn b.fee
    have hs := b.lead_size hn e he
    refine ⟨((g.modes P hi).weight e.alt.1.val).1.le, fun a => ?_, hs.bound, hs.nonneg,
      hs.logarithm, fun a => ?_⟩
    · exact ((hl hn).1 a).budget (b.main n j hn e a).size (g.strike_bound P e.strike)
        hw e.alt.1.property b.one b.logarithm
    · exact ((hl hn).2 a).budget (b.internal n j hn e he a).size
        (g.strike_bound P e.strike) hw e.alt.1.property b.one b.logarithm
        (one_le_commonHeight w.w P)

/-- Input to `PricePlan.ofGates` with the original unsigned blocks
and with no further numerical or threshold choices. -/
def packet (h : b.Covers Y b₀) (p : b.Depths) : g.PacketGates P d Y b₀ :=
  ⟨g.packetCounts P hi V T, b.gates h, b.prices h p⟩

end PacketBlocks
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
