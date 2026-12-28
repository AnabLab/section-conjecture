import SectionConjecture.LogBound.TorusLevels.DirectCommon

/-!
# Collect the two H banks before fixing the packet delay

For the packet input to Coverage.assemble, the marks, calendar and margin already fix
the types of the banks. The later instruction delay only shortens the raw tail. We
choose the two banks, their common axes and their depth estimates on one tail, retaining
the caller's evidence for the very same banks at each request (trmean 190–268).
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
local instance issuedHDaysLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance issuedHDaysDigit : Digit := ⟨2, Nat.prime_two⟩
local instance issuedHDaysArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PreparedPlan

open OperandLetters OperandSheets PricePlan JointPlan.Centres OperandCosts
open PriceChange.RoleSlots

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime} (a : PreparedPlan r E B t w₁ z₀)

variable {a} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w₁.w.q}

namespace DirectCommon

variable (a hi P)
  (T₀ : Prescriptions (2 * f.π.a) d a.plan.Active) (η : ℝ)
  (Δ : Type) [Fintype Δ] (r₀ : ℕ) (charge : ℝ)

/-- The calendar threshold before adding either packet delay. -/
abbrev rawStart (j : ℕ) : ℕ :=
  (a.plan.issuedCounts P hi (a.calendar i hi) (T₀.instructions 0)).start j

/-- Both fitted banks on a single day. All labels use the same axes and time divisor. -/
structure HDay (n j : ℕ) (ν : Request (2 * f.π.a) d) (y₀ : a.plan.Active) where
  lead : P.Label → a.plan.FittedAt P hi (a.calendar i hi) (T₀.instructions 0) η n j ν y₀ .H
  inside : P.Label → a.plan.FittedAt P hi (a.calendar i hi) (T₀.instructions 0) η n j ν y₀ .H
  axes : BeltAxes Δ (a.plan.params i P).ordinary (a.plan.params i P).privateDim r₀
    y₀.1.val.val.1 charge
  arc : ∀ ℓ, HSlots.BlockLabel ((lead ℓ).2.registered (T₀.instructions 0) ν y₀ .H).block
    axes.ord.arc (axes.dep.arc (r.round.k i) y₀.1.exponent) axes.layout.arc axes.wind axes.shift
  common : ∀ ℓ, HSlots.BlockLabel ((inside ℓ).2.registered (T₀.instructions 0) ν y₀ .H).block
    axes.ord.common (axes.dep.common (r.round.k i) y₀.1.exponent) axes.layout.common
    (axes.wind ∘ shared) (axes.shift ∘ shared)

variable {a hi P T₀ η Δ r₀ charge}
  {n j : ℕ} {ν : Request (2 * f.π.a) d} {y₀ : a.plan.Active}

/-- A single pair of offsets pays both orders and both operands at a label. -/
def HDay.Paid (day : HDay a hi P T₀ η Δ r₀ charge n j ν y₀) (hn : rawStart a hi P T₀ j ≤ n)
    (growth : ℝ) (ℓ : P.Label) (off : ℝ × ℝ) : Prop :=
  OperandCosts.Lead (day.lead ℓ).1 a.plan.env.F r.window.toBand
    y₀.1.val.val.1 y₀.1.exponent growth off.1 off.2 (OperandPairs.orders hn y₀) ∧
  OperandCosts.Common (day.inside ℓ).1 a.plan.env.F
    (commonHeight w₁.w P) y₀.1.exponent growth off.1 off.2 (OperandPairs.orders hn y₀)

variable (a hi P T₀ η Δ r₀ charge)

/-- The H schedule. The delay may subsequently be increased for ordinary tests. -/
structure HDays (growth : ℝ) where
  delay : ℕ → ℕ
  day : ∀ n j, delay j ≤ n → rawStart a hi P T₀ j ≤ n → ∀ ν y₀,
    HDay a hi P T₀ η Δ r₀ charge n j ν y₀
  depths : ∀ j ν y₀ ℓ, ∃ off, ∀ᶠ n in atTop, ∀ hd hn, (day n j hd hn ν y₀).Paid hn growth ℓ off

variable {a hi P T₀ η Δ r₀ charge} {growth : ℝ}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] [Fintype Δ] in
/-- One delay works for all requests and alternatives. Preserve extra information on the
same chosen day, for use in the slice and receiver comparisons. -/
theorem HDays.collect
    (ok : ∀ {n j ν y₀}, HDay a hi P T₀ η Δ r₀ charge n j ν y₀ → Prop)
    (eventual : ∀ j ν y₀, ∃ off : P.Label → ℝ × ℝ, ∀ᶠ n in atTop,
      ∀ hn : rawStart a hi P T₀ j ≤ n, ∃ day : HDay a hi P T₀ η Δ r₀ charge n j ν y₀,
        ok day ∧ ∀ ℓ, day.Paid hn growth ℓ (off ℓ)) :
    ∃ s : HDays a hi P T₀ η Δ r₀ charge growth,
      ∀ n j hd hn ν y₀, ok (s.day n j hd hn ν y₀) := by
  choose off hoff using eventual
  have all (j : ℕ) : ∀ᶠ n in atTop, ∀ ν y₀, ∀ hn : rawStart a hi P T₀ j ≤ n,
      ∃ day : HDay a hi P T₀ η Δ r₀ charge n j ν y₀,
        ok day ∧ ∀ ℓ, day.Paid hn growth ℓ (off j ν y₀ ℓ) :=
    eventually_all.mpr fun ν => eventually_all.mpr (hoff j ν)
  choose delay hd using fun j => eventually_atTop.mp (all j)
  choose day good paid using hd
  let s : HDays a hi P T₀ η Δ r₀ charge growth :=
    { delay := delay
      day := fun n j h hn ν y₀ => day j n h ν y₀ hn
      depths := fun j ν y₀ ℓ => ⟨off j ν y₀ ℓ, Eventually.of_forall fun n h hn =>
        paid j n h ν y₀ hn ℓ⟩ }
  exact ⟨s, fun n j h hn ν y₀ => good j n h ν y₀ hn⟩

variable (c : a.DirectCommon U₁ lifts i hi P d)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Raw calendar bounds survive either delay. -/
theorem raw_ready (hn : c.counts.start j ≤ n) :
    rawStart a hi P (c.spread.generic.table lifts).prescription j ≤ n :=
  le_trans (max_le_max (Nat.zero_le _) le_rfl) hn

/-- Install exactly the two banks of the H schedule at any sufficiently late joint
delay, without changing the calendar order, labels, margin, or offsets. -/
def HDays.blocks (s : HDays a hi P (c.spread.generic.table lifts).prescription c.η
    Δ r₀ charge c.cost.growth) (later : s.delay ≤ c.delay)
    (V₀ : IntermediateField ℚ qbar) [FiniteDimensional ℚ V₀] :
    c.HBlocks Δ r₀ charge V₀ where
  lead n j hn ν y₀ := (s.day n j ((later j).trans (packetCounts.ready hn).1)
    (raw_ready c hn) ν y₀).lead
  inside n j hn ν y₀ := (s.day n j ((later j).trans (packetCounts.ready hn).1)
    (raw_ready c hn) ν y₀).inside
  axes n j hn ν y₀ := (s.day n j ((later j).trans (packetCounts.ready hn).1)
    (raw_ready c hn) ν y₀).axes
  arc n j hn ν y₀ := (s.day n j ((later j).trans (packetCounts.ready hn).1)
    (raw_ready c hn) ν y₀).arc
  common n j hn ν y₀ := (s.day n j ((later j).trans (packetCounts.ready hn).1)
    (raw_ready c hn) ν y₀).common
  depths j ν y₀ ℓ := by
    obtain ⟨off, h⟩ := s.depths j ν y₀ ℓ
    refine ⟨off.1, off.2, ?_⟩
    filter_upwards [h] with n paid hn
    have hd := (later j).trans (packetCounts.ready hn).1
    let day := s.day n j hd (raw_ready c hn) ν y₀
    have ok := paid hd (raw_ready c hn)
    have hg := zero_lt_one.trans_le c.cost.one
    exact ⟨lead_depths c.table ν y₀ .H (day.lead ℓ).2 hg ok.1,
      ordinary_depths c.table ν y₀ .H (day.inside ℓ).2 hg
        (zero_lt_one.trans_le (one_le_commonHeight w₁.w P)) ok.2⟩

end DirectCommon
end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
