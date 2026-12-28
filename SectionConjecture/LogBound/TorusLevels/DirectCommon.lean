import SectionConjecture.LogBound.TorusLevels.BeltIssue
import SectionConjecture.LogBound.OperandCosts.Idle

/-!
# Common choices of the direct packets

Doubt 13, `K.packetsTask`: one place for the shared choices of a packet (spread table,
delay, margin `η`, room on all five tests, growth and fee), the ordinary blocks off `H`
and the two collected `H` banks, assembled by `DirectIssue.ofBelts` into a direct design.
The ordinary operands are actual readings of all five lists (trchoice 372, pojoin 19).
-/

set_option autoImplicit false

noncomputable section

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
local instance directCommonLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance directCommonDigit : Digit := ⟨2, Nat.prime_two⟩
local instance directCommonArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric



namespace PreparedPlan

open OperandLetters OperandSheets PricePlan JointPlan.Centres OperandCosts
open PriceChange.RoleSlots

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime} (a : PreparedPlan r E B t w₁ z₀)

/-- **The common choices at one packet** for the direct issue on the two collected H banks
(trchoice 348–425, trmean 190–222). The calendar `a.calendar i hi`, the active
alternatives `a.plan.Active` and the trace `a.trace` are those of the prepared plan. Here
are fixed the table (spread and delay), the margin `Placements.fixedMargin (r.round.k i) η`
with room on all five tests, the growth bound and fee (`cost`) and the format bound
(`letters`). The stage threshold `hi : a.plan.threshold ≤ i` already covers the actual
pairing of the receiver, which is fixed before the packet and its centres. The delay takes
only the thresholds of the ordinary and H banks; the receiver's list assembly needs none. -/
structure DirectCommon (U₁ : Type) [CommRing U₁] [IsDomain U₁] (lifts : ℕ+) (i : ℕ)
    (hi : a.plan.threshold ≤ i) (P : Packet r E D B U.W t i w₁.w.q) (d : ℕ) where
  spread : SpreadFrames U₁ (2 * f.π.a) d a.plan.Active
  delay : ℕ → ℕ
  η : ℝ
  hη : 0 < η
  room : a.plan.ScoreRoom ((spread.generic.table lifts).prescription.instructions delay) η
  cost : Placements.Prices a.plan i z₀
    ((spread.generic.table lifts).prescription.instructions delay).limit
  letters : (((spread.generic.table lifts).prescription.instructions delay).limit : ℝ) + 2 ≤
    a.plan.env.F

variable {a} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w₁.w.q}

namespace DirectCommon

variable (c : a.DirectCommon U₁ lifts i hi P d)

/-- The instruction table of the common choices. -/
abbrev table : Instructions (2 * f.π.a) d a.plan.Active :=
  (c.spread.generic.table lifts).prescription.instructions c.delay

/-- The issued counts on the calendar of the plan. -/
abbrev counts := a.plan.issuedCounts P hi (a.calendar i hi) c.table

/-- An actual bank at this calendar length, fitted with the common margin. -/
abbrev Fitted (n j : ℕ) (ν : Request (2 * f.π.a) d) (y : a.plan.Active) (τ : LogBound.Test) :=
  a.plan.FittedAt P hi (a.calendar i hi) c.table c.η n j ν y τ

/-- **The ordinary blocks.** For the four tests other than H, an actual fitted bank on each
label at every raw index from the start, and on each label the ordinary depth estimate
with a pair of offsets on an eventual tail. -/
structure Ordinary where
  main : ∀ n j, c.counts.start j ≤ n → ∀ ν y τ, τ ≠ LogBound.Test.H → P.Label →
    c.Fitted n j ν y τ
  depths : ∀ j ν y τ (hτ : τ ≠ LogBound.Test.H) (ℓ : P.Label), ∃ C₁ C₂ : ℝ, ∀ᶠ n in atTop,
    ∀ hn : c.counts.start j ≤ n,
      Common (main n j hn ν y τ hτ ℓ).1 a.plan.env.F (commonHeight w₁.w P) y.1.exponent
        c.cost.growth C₁ C₂ (OperandPairs.orders hn y)

/-- The two numerical conditions under which an actual ordinary bank is issued on a day:
it fits with the common margin, and it passes the ordinary test at the offsets `C₁`, `C₂`
fixed at issue (trmean 190–222). -/
def Retained {n j : ℕ} (hn : c.counts.start j ≤ n) (ν : Request (2 * f.π.a) d)
    (y : a.plan.Active) (τ : LogBound.Test)
    (A : Banks (c.table.design n j ν y τ) (c.counts.len n j ν y)
      ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim)) (C₁ C₂ : ℝ) : Prop :=
  A.Fits (P.two w₁.w) n j (a.plan.cutoff + Placements.fixedMargin (r.round.k i) c.η j /
      (units (P.two w₁.w) n j).R) a.plan.env ∧
    Common A a.plan.env.F (commonHeight w₁.w P) y.1.exponent c.cost.growth C₁ C₂
      (OperandPairs.orders hn y)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- The idle bank fits with the common margin on every day, by the room and the format
bound of the table. -/
theorem idle_fitted {n j : ℕ} (hn : c.counts.start j ≤ n) (ν : Request (2 * f.π.a) d)
    (y : a.plan.Active) (τ : LogBound.Test) :
    (Banks.idle (c.table.design n j ν y τ) (c.counts.len n j ν y)
      ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim)).Fits (P.two w₁.w) n j
      (a.plan.cutoff + Placements.fixedMargin (r.round.k i) c.η j /
        (units (P.two w₁.w) n j).R) a.plan.env := by
  refine Banks.idle_fits (P.two w₁.w) n j (c.counts.positive n j hn ν y)
    ((add_le_add_left (Nat.cast_le.mpr (c.table.bound n j ν y τ)) 2).trans c.letters) ?_
  rw [Placements.fixedMargin_units]
  exact c.room n j ν y τ

/-- **The issued ordinary blocks** from actual banks and offsets fixed at issue. On a day
where the actual bank satisfies `Retained` it is issued; otherwise the idle bank. Only the
retained days of the sample are read later, and on them the actual bank is issued
(`ordinaryOf_main`). The depth estimate holds on every day. -/
noncomputable def ordinaryOf
    (actual : ∀ n j ν y τ, τ ≠ LogBound.Test.H → P.Label →
      Banks (c.table.design n j ν y τ) (c.counts.len n j ν y)
        ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim))
    (offsets : ℕ → Request (2 * f.π.a) d → a.plan.Active → LogBound.Test → P.Label → ℝ × ℝ)
    (hoff : ∀ j ν y τ ℓ, 0 ≤ (offsets j ν y τ ℓ).1 ∧ 0 ≤ (offsets j ν y τ ℓ).2) :
    c.Ordinary where
  main n j hn ν y τ hτ ℓ :=
    haveI := Classical.propDecidable
    if h : c.Retained hn ν y τ (actual n j ν y τ hτ ℓ) (offsets j ν y τ ℓ).1
        (offsets j ν y τ ℓ).2 then ⟨actual n j ν y τ hτ ℓ, h.1⟩
    else ⟨Banks.idle _ _ _, c.idle_fitted hn ν y τ⟩
  depths j ν y τ hτ ℓ := by
    refine ⟨(offsets j ν y τ ℓ).1, (offsets j ν y τ ℓ).2, Eventually.of_forall fun n hn => ?_⟩
    by_cases h : c.Retained hn ν y τ (actual n j ν y τ hτ ℓ) (offsets j ν y τ ℓ).1
        (offsets j ν y τ ℓ).2
    · simp only [h, ↓reduceDIte]
      exact h.2
    · simp only [h, ↓reduceDIte]
      exact Banks.idle_common (zero_le_one.trans a.plan.env.one) (P.two w₁.w)
        (zero_le_one.trans (one_le_commonHeight w₁.w P)) (zero_le_one.trans c.cost.one)
        (hoff j ν y τ ℓ).1 (hoff j ν y τ ℓ).2

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- On a retained day the issued ordinary bank is the actual one. -/
theorem ordinaryOf_main {actual offsets hoff} {n j : ℕ} (hn : c.counts.start j ≤ n)
    (ν : Request (2 * f.π.a) d) (y : a.plan.Active) (τ : LogBound.Test)
    (hτ : τ ≠ LogBound.Test.H) (ℓ : P.Label)
    (h : c.Retained hn ν y τ (actual n j ν y τ hτ ℓ) (offsets j ν y τ ℓ).1
      (offsets j ν y τ ℓ).2) :
    ((c.ordinaryOf actual offsets hoff).main n j hn ν y τ hτ ℓ).1 = actual n j ν y τ hτ ℓ := by
  simp only [ordinaryOf, h, ↓reduceDIte]

/-- **The two collected H banks** (trchoice 407–425, trmean 190–268): the lead and the
common bank on each label, the shared axes, both block labels, and on each label the lead
and internal depth estimates with one pair of offsets on one eventual tail. -/
structure HBlocks (Δ : Type) [Fintype Δ] (r₀ : ℕ) (charge : ℝ)
    (V₀ : IntermediateField ℚ qbar) [FiniteDimensional ℚ V₀] where
  lead : ∀ n j, c.counts.start j ≤ n → ∀ ν y, P.Label → c.Fitted n j ν y .H
  inside : ∀ n j, c.counts.start j ≤ n → ∀ ν y, P.Label → c.Fitted n j ν y .H
  axes : ∀ n j, c.counts.start j ≤ n → ∀ (_ : Request (2 * f.π.a) d) (y : a.plan.Active),
    BeltAxes Δ (a.plan.params i P).ordinary (a.plan.params i P).privateDim r₀
      y.1.val.val.1 charge
  arc : ∀ n j hn ν y ℓ, let q := axes n j hn ν y
    HSlots.BlockLabel ((lead n j hn ν y ℓ).2.registered c.table ν y .H).block
      q.ord.arc (q.dep.arc (r.round.k i) y.1.exponent) q.layout.arc q.wind q.shift
  common : ∀ n j hn ν y ℓ, let q := axes n j hn ν y
    HSlots.BlockLabel ((inside n j hn ν y ℓ).2.registered c.table ν y .H).block
      q.ord.common (q.dep.common (r.round.k i) y.1.exponent) q.layout.common
      (q.wind ∘ shared) (q.shift ∘ shared)
  depths : ∀ j ν y (ℓ : P.Label), ∃ C₁ C₂ : ℝ, ∀ᶠ n in atTop, ∀ hn : c.counts.start j ≤ n,
    ((lead n j hn ν y ℓ).2.registered c.table ν y .H).block.Lead r.window.toBand
      y.1.val.val.1 y.1.exponent c.cost.growth C₁ C₂ (OperandPairs.orders hn y) ∧
    ((inside n j hn ν y ℓ).2.registered c.table ν y .H).block.Ordinary
      (commonHeight w₁.w P) y.1.exponent c.cost.growth C₁ C₂ (OperandPairs.orders hn y)

variable {c} {Δ : Type} [Fintype Δ] {r₀ : ℕ} {charge : ℝ}
  {V₀ : IntermediateField ℚ qbar} [FiniteDimensional ℚ V₀]

/-- The main banks of all five tests: the lead bank at H, the ordinary ones elsewhere. -/
def mainOf (o : c.Ordinary) (h : c.HBlocks Δ r₀ charge V₀) :
    ∀ n j, c.counts.start j ≤ n → ∀ ν y τ, P.Label → c.Fitted n j ν y τ :=
  fun n j hn ν y τ ℓ => if hτ : τ = .H then hτ.symm ▸ h.lead n j hn ν y ℓ
    else o.main n j hn ν y τ hτ ℓ

/-- The registered pairs of both halves at the common margin and prices. -/
abbrev pairs (o : c.Ordinary) (h : c.HBlocks Δ r₀ charge V₀) :=
  beltPairs (g := a.plan) (P := P) (hi := hi) (V := a.calendar i hi) (T := c.table)
    c.hη c.cost (mainOf o h) h.inside

/-- **The trace slices**: at every raw H key a single slice covers both readings at the
prescribed price (PacketBlocks 127–137). -/
def Slices (o : c.Ordinary) (h : c.HBlocks Δ r₀ charge V₀) (Y : Roof qbar Set.univ) :
    Prop :=
  (pairs o h).packet.Covers Y a.trace

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- The depth estimates of the registered pairs: ordinary ones off H from the banks,
both H estimates from the H blocks, made uniform over the finite labels
(`OperandPairs.Depths.of_labels`). -/
theorem depths (o : c.Ordinary) (h : c.HBlocks Δ r₀ charge V₀) : (pairs o h).Depths := by
  let _ := Fintype.ofFinite P.Label
  refine OperandPairs.Depths.of_labels _ (fun j ν y τ hτ ℓ => ?_) h.depths
  obtain ⟨C₁, C₂, hC⟩ := o.depths j ν y τ hτ ℓ
  refine ⟨C₁, C₂, ?_⟩
  filter_upwards [hC] with n hn hstart
  have hb := ordinary_depths c.table ν y τ (o.main n j hstart ν y τ hτ ℓ).2
    (zero_lt_one.trans_le c.cost.one) (zero_lt_one.trans_le (one_le_commonHeight w₁.w P))
    (hn hstart)
  simpa only [pairs, beltPairs, mainOf, hτ, ↓reduceDIte] using hb

/-- **The direct issue at one packet from the common choices and both halves**
(`DirectIssue.ofBelts`). -/
def directIssue (o : c.Ordinary) (h : c.HBlocks Δ r₀ charge V₀) {Y : Roof qbar Set.univ}
    (s : Slices o h Y) : a.DirectIssue U₁ lifts i hi P d Y Δ (2 ^ r₀) charge :=
  DirectIssue.ofBelts a lifts hi P c.spread c.delay V₀ c.hη c.room c.cost (mainOf o h)
    h.inside h.axes h.arc h.common (depths o h) s

end DirectCommon
end PreparedPlan

namespace GateSequence

open PreparedPlan

variable {z₀ : Regime} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {Δ : Type} [Fintype Δ] {r₀ : ℕ} {charge : ℝ}

/-- **The direct issuing family from common choices.** Growing prepared plans, and at
every accurate packet and family of centres the common choices, the ordinary blocks,
the two collected H banks and their trace slices. The spread ring, lift count, error
alphabet, time divisor `2 ^ r₀`, coefficient field and charge are fixed across packets. -/
structure CommonDesign (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
    (B : Disk l.T ℂ_[p]) (t d : ℕ) (Y : Roof qbar Set.univ)
    (H : D.ListOnOpen z A.rate A.field A.exponent) (w : ∀ j, Working (O j)) (z₀ : Regime)
    (U₁ : Type) [CommRing U₁] [IsDomain U₁] (lifts : ℕ+)
    (Δ : Type) [Fintype Δ] (r₀ : ℕ) (charge : ℝ)
    (V₀ : IntermediateField ℚ qbar) [FiniteDimensional ℚ V₀] where
  lists : ∀ j, PreparedPlan r E B t (w j) z₀
  grows : Tendsto (fun j => (lists j).plan.depth) atTop atTop
  common : ∀ j i, ∀ hi : (lists j).plan.threshold ≤ i, Accurate r D (lists j).plan.watch i →
    ∀ P : Packet r E D B (O j).W t i (w j).w.q, (∀ a : P.Label, Centre P a H) →
      (lists j).DirectCommon U₁ lifts i hi P d
  ordinary : ∀ j i hi hw P C, (common j i hi hw P C).Ordinary
  blocks : ∀ j i hi hw P C, (common j i hi hw P C).HBlocks Δ r₀ charge V₀
  slices : ∀ j i hi hw P C,
    DirectCommon.Slices (ordinary j i hi hw P C) (blocks j i hi hw P C) Y

variable {V₀ : IntermediateField ℚ qbar} [FiniteDimensional ℚ V₀]

/-- The direct design of the common choices. -/
def CommonDesign.direct (v : CommonDesign r E B t d Y H w z₀ U₁ lifts Δ r₀ charge V₀) :
    DirectDesign r E B t d Y H w z₀ U₁ lifts Δ (2 ^ r₀) charge where
  lists := v.lists
  grows := v.grows
  entry j i hi hw P C :=
    PreparedPlan.DirectCommon.directIssue (v.ordinary j i hi hw P C)
      (v.blocks j i hi hw P C) (v.slices j i hi hw P C)

end GateSequence
end
end SectionConjecture.LogBound.TorusLevels
