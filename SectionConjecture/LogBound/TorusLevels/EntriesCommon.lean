import SectionConjecture.LogBound.TorusLevels.IssuedEntries
import SectionConjecture.LogBound.TorusLevels.RetainedRates

/-!
# The ordinary test on the issue-time entries

Doubt 13, `K.packetsTask`, ordinary blocks (trmean 190–222, trchoice 348–425). The actual
ordinary banks of `IssuedEntries` are, day by day, the banks compiled from the issued reset
entries (`IssuedEntries.bank`, `IssuedEntries.design`). If on an eventual tail of each label
the rates of the day (`DayRates`) pay the compiled bank at offsets fixed before the day, the
actual banks pass the ordinary depth test on the tail (`commonOnTail_of_entries`). This is
the condition `CommonOnTail` of the ordinary origin.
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
local instance entriesCommonLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance entriesCommonDigit : Digit := ⟨2, Nat.prime_two⟩
local instance entriesCommonArena : Arena.Facts := Arena.Facts.holds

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

variable (c : a.DirectCommon U₁ lifts i hi P d)

open SeedEstimates.ArchSlice ResetEntry
open Schanuel Presentation Circuit CAT Window Arith
open HodgeBounds.FourierGates Pitch.Stock SurfaceEnergy.JetCost Construction Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput MovingGates
open PriceChange PriceChange.TerminalBudget ScalarGates CostedLists
open OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

omit [Fact p.Prime] [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F]
  [Algebra f.π.F ℂ] in
/-- The ordinary depth test passes from a bank to a bank that is heterogeneously equal to
it, once the designs, the lengths and the numbers of slots agree. -/
theorem common_of_heq {D D' : Design} {h h' o o' : ℕ} {A : Banks D h o}
    {A' : Banks D' h' o'} (eD : D' = D) (eh : h' = h) (eo : o' = o) (e : HEq A A')
    {F' H s g C₁ C₂ κ : ℝ} {m₀ b₀ j₀ : ℕ} {q : Cutoffs κ (Flags.Amplitude.dyadic m₀) b₀ j₀}
    (h₀ : Common A' F' H s g C₁ C₂ q) : Common A F' H s g C₁ C₂ q := by
  subst eD eh eo
  cases e
  exact h₀

open Classical in
/-- **The rates of one day** (trmean 190–222). The data with which the packet rate table
pays the bank compiled on a day from the issued entries (`ResetExtension.bank`): the last
budget of the day is the shared terminal fare of a ramp and a regular fee, the point and
seed charges of the issued entries and the frame fee are bounded by the offsets `C₁` and
`C₂`, and the hypotheses of `ResetEntry.banks_rates_common` hold at the cutoffs `q`. -/
structure DayRates {F : OccurrenceFormat} {kₑ Jₑ αₑ : ℝ} {Aₑ : Type} [Fintype Aₑ] {Bₑ : Type}
    {index : Aₑ ≃ Bₑ} {xₑ : Bₑ → F.Entry kₑ Jₑ αₑ} {route : DayRoute F xₑ}
    {mₑ nRaw W : ℕ} [NeZero W] {sizes : ℕ → ℕ} [∀ z, NeZero (sizes z)]
    {N : ℕ} {order : Fin N ≃ Aₑ × Fin W}
    (u : ResetExtension index xₑ route mₑ nRaw W sizes order)
    {κ : ℝ} {m₀ b₀ j₀ : ℕ} (q : Cutoffs κ (Flags.Amplitude.dyadic m₀) b₀ j₀)
    (F' H s g C₁ C₂ : ℝ) where
  /-- The packet rate table. -/
  rt : PacketRates
  /-- The growth is paid by the table at the scale of the cutoffs. -/
  paid : rt.Paid κ g
  /-- The number of repetitions of the regular fee. -/
  extra : ℕ
  /-- The first ramp axis. -/
  y₁ : F.Y
  /-- The second ramp axis. -/
  y₂ : F.Y
  /-- The ramp length. -/
  j : ℕ
  /-- The ramp radius. -/
  R₀ : ℕ
  [ne : NeZero R₀]
  /-- The frame alphabet. -/
  A₀ : Type
  [fin : Fintype A₀]
  /-- The unit ramp budget. -/
  w₀ : GrowthBudget F.L route.p
  /-- The regular fee. -/
  regular : GrowthBudget F.L route.p
  /-- The frame part of the fixed offset. -/
  C₀ : ℝ
  /-- The seed part of the fixed offset. -/
  Cs : ℝ
  /-- The covered multiple of the regular fee. -/
  Cr : ℝ
  last : u.last = sharedFare extra (rampPrice (2 ^ q.taylor) y₁ y₂ j R₀ w₀) regular
  hp : (pointCharge u.φ u.issued : GrowthBudget F.L route.p).offset ≤ C₁
  hs : (seedCharge u.φ u.issued : GrowthBudget F.L route.p).offset ≤ Cs
  hframe : frameBound R₀ A₀ ≤ C₀
  hsum : Cs + C₀ ≤ C₂
  hκ : 2 ≤ κ
  hm : (2 : ℝ) ^ m₀ ≤ κ
  hcount : (Fintype.card F.Y : ℝ) ≤ F'
  h₁ : R₀ * j = (route.p y₁ : ℕ)
  h₂ : R₀ * j = (route.p y₂ : ℕ)
  hw : ∀ v σ, w₀.b v σ =
    ScalarGates.unitCost v R₀ A₀ (2 ^ q.taylor) (route.p y₁) (route.p y₂) j j
  hH : 1 ≤ H
  hmesh₁ : Real.log (route.p y₁ : ℕ) ≤ rt.mesh * H
  hmesh₂ : Real.log (route.p y₂ : ℕ) ≤ rt.mesh * H
  hCr : 1 ≤ Cr
  hreg : regular.offset ≤ Cr * ((1 + 2 ^ q.taylor) * κ)
  hcov : rt.Covers κ ((extra : ℝ) * Cr)
  pay : ∀ y, AxisPaid u.issued route.y₀ y g H (κ ^ s) (route.S y) ∧
    AxisCharge g H (κ ^ s) (w₀.slope y) (route.S y) ∧
    AxisCharge g H (κ ^ s) (regular.slope y) (route.S y)

attribute [instance] DayRates.ne DayRates.fin

omit [Fact p.Prime] [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F]
  [Algebra f.π.F ℂ] in
/-- **The rates of a day pay its compiled bank.** -/
theorem DayRates.common {F : OccurrenceFormat} {kₑ Jₑ αₑ : ℝ} {Aₑ : Type} [Fintype Aₑ]
    {Bₑ : Type} {index : Aₑ ≃ Bₑ} {xₑ : Bₑ → F.Entry kₑ Jₑ αₑ} {route : DayRoute F xₑ}
    {mₑ nRaw W : ℕ} [NeZero W] {sizes : ℕ → ℕ} [∀ z, NeZero (sizes z)]
    {N : ℕ} {order : Fin N ≃ Aₑ × Fin W}
    {u : ResetExtension index xₑ route mₑ nRaw W sizes order}
    {κ : ℝ} {m₀ b₀ j₀ : ℕ} {q : Cutoffs κ (Flags.Amplitude.dyadic m₀) b₀ j₀}
    {F' H s g C₁ C₂ : ℝ} (w : DayRates u q F' H s g C₁ C₂) :
    Common u.bank F' H s g C₁ C₂ q := by
  classical
  have hy : ∀ a, (u.issued a).axes false = route.y₀ := fun a => by
    rw [u.axes a]; exact route.hy _
  have := ResetEntry.banks_rates_common W sizes u.fit u.tree u.q u.hc u.K u.hz u.φ route.S
    route.slot route.wind route.shift order u.issued q w.rt w.paid hy w.hp w.hs w.extra w.y₁
    w.y₂ w.j w.R₀ w.A₀ w.w₀ w.regular w.hκ w.hm w.hcount w.h₁ w.h₂ w.hw w.hH w.hmesh₁
    w.hmesh₂ w.hframe w.hCr w.hreg w.hcov w.pay
  unfold ResetExtension.bank
  rw [w.last]
  exact this.mono le_rfl w.hsum

variable {c} {κ J α : ℝ} {Sd : Type} {hall : Sd → MarkedSystems.Hall}
  {frames : ∀ s, MarkedCharts.SeedFrames (hall s)}
  {levels : Request (2 * f.π.a) d → a.plan.Active → Sd → ℕ}
  {reserved : Request (2 * f.π.a) d → a.plan.Active → ∀ τ : LogBound.Test,
    τ ≠ LogBound.Test.H → P.Label → EntryPrograms κ J α → Prop}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- **The ordinary test on the issue-time entries** (trmean 190–222, trchoice 348–425).
Suppose that for every request, alternative, ordinary test and label, on an eventual tail of
days, the bank compiled from the issued entries of the day is paid by the rates of the day
at the offsets `offsets`, fixed before the day. Then the actual banks of the entries pass
the ordinary depth test on the tail at these offsets. -/
theorem commonOnTail_of_entries (x : c.IssuedEntries κ J α frames levels reserved)
    (offsets : ℕ → Request (2 * f.π.a) d → a.plan.Active → LogBound.Test → P.Label → ℝ × ℝ)
    (rates : ∀ j ν y τ (hτ : τ ≠ LogBound.Test.H) (ℓ : P.Label), ∀ᶠ n in atTop,
      ∀ hn : c.counts.start j ≤ n,
        Nonempty (DayRates (x.ext n j hn ν y τ hτ ℓ) (OperandPairs.orders hn y)
          a.plan.env.F (commonHeight w₁.w P) y.1.exponent c.cost.growth
          (offsets j ν y τ ℓ).1 (offsets j ν y τ ℓ).2)) :
    c.CommonOnTail x.actual offsets := by
  intro j ν y τ hτ ℓ
  filter_upwards [rates j ν y τ hτ ℓ] with n hr hn
  obtain ⟨w⟩ := hr hn
  exact common_of_heq (x.design n j hn ν y τ hτ ℓ) rfl (x.reading ν y τ hτ ℓ).slots
    (x.bank n j hn ν y τ hτ ℓ) w.common

end DirectCommon
end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
end
