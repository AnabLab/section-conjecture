import SectionConjecture.LogBound.TorusLevels.DirectRetained
import SectionConjecture.LogBound.PriceChange.RatesCommon

/-!
# Retained ordinary banks paid by the packet rate table

Doubt 13, `K.packetsTask`, ordinary blocks (trmean 190–222). A day's ordinary bank is
compiled from its issued entries (`ResetEntry.banks`) with the shared terminal fare
(`sharedFare`). Suppose its design and length are those of the common table, it fits with
the common margin, and the growth of the plan is paid by the packet rate table
(`PacketRates.Paid` at the physical scale `r.round.k i`). Then it is retained at the
offsets `C₁`, `C₂ + C₀` fixed at issue (`DirectCommon.retained_of_rates`).

This is the `Retained` clause of the reading of the issued day on the selected tail. The
fit comes from the bank observed at the sample (`Plant.Readings.observed_on_packet`,
`Installation.reset_cutback_fits`, `Banks.Fits.of_heq`).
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
local instance retainedRatesLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance retainedRatesDigit : Digit := ⟨2, Nat.prime_two⟩
local instance retainedRatesArena : Arena.Facts := Arena.Facts.holds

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

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
set_option maxHeartbeats 400000 in
/-- **A compiled ordinary bank paid by the rate table is retained.** The bank of a day is
compiled from its issued entries `x` with the shared terminal fare. Suppose its design and
length are those of the common table (`eD`, `eh`), and it fits with the common margin. Suppose
moreover that the growth `c.cost.growth` of the plan is paid by the packet rate table at
the physical scale, and that the table's mesh and copies cover the ramp depths and the
regular fee. Then the bank, read in the table design, is retained at the offsets `C₁` and
`C₂ + C₀` fixed at issue (trmean 190–222). -/
theorem retained_of_rates {n j : ℕ} (hn : c.counts.start j ≤ n) (ν : Request (2 * f.π.a) d)
    (y : a.plan.Active) (τ : LogBound.Test)
    {kₑ Jₑ αₑ ηₑ : ℝ} {Yₑ Lₑ : Type} [Fintype Yₑ] [DecidableEq Yₑ] [Field Lₑ] [NumberField Lₑ]
    {nₑ : ℕ} {Mₑ : Reg ℕ} {iₑ : ℕ} {mₑ mₑ' : Menu} {Rₑ : Type} {rₑ : Rₑ → List ℝ}
    {Aₑ : Type} [Fintype Aₑ] (Pₑ : ℕ) [NeZero Pₑ] (dₑ : ℕ → ℕ) [∀ i, NeZero (dₑ i)]
    {tₑ Cₑ ζₑ : ℝ} (fit : Fits (Sum.elim (pairSites kₑ mₑ mₑ') rₑ) tₑ)
    (F : SignalTerms.Tree Rₑ) (qₑ : ℕ) (hc : 0 < Cₑ) (Kₑ : ℝ) (hz : 0 < ζₑ)
    (φ : Lₑ →+* qbar) {depth : Yₑ → ℕ+} (S : Yₑ → ℝ)
    (slot : Yₑ ↪ Fin ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim))
    (wind : Yₑ → ℕ+) (shift : Yₑ → Circle) {N : ℕ} (order : Fin N ≃ Aₑ × Fin Pₑ)
    (x : Aₑ → ResetEntry kₑ Jₑ αₑ ηₑ nₑ Mₑ iₑ mₑ mₑ' rₑ Yₑ Lₑ)
    (eD : pairDesign fit F qₑ hc Kₑ hz = c.table.design n j ν y τ)
    (eh : N = c.counts.len n j ν y)
    (rt : PacketRates) (paid : rt.Paid (r.round.k i) c.cost.growth) {y₀ : Yₑ}
    (hy : ∀ j, (x j).axes false = y₀) {C₀ C₁ C₂ Cr : ℝ}
    (hp : (pointCharge φ x : GrowthBudget Lₑ depth).offset ≤ C₁)
    (hs : (seedCharge φ x : GrowthBudget Lₑ depth).offset ≤ C₂)
    (extra : ℕ) (y₁ y₂ : Yₑ) (jₑ R₀ : ℕ) [NeZero R₀]
    (A₀ : Type) [Fintype A₀] (w₀ regular : GrowthBudget Lₑ depth)
    (hκ : 2 ≤ (r.round.k i : ℝ)) (hm : (2 : ℝ) ^ y.1.val.val.2.2 ≤ r.round.k i)
    (hcount : (Fintype.card Yₑ : ℝ) ≤ a.plan.env.F)
    (h₁ : R₀ * jₑ = (depth y₁ : ℕ)) (h₂ : R₀ * jₑ = (depth y₂ : ℕ))
    (hw : ∀ v σ, w₀.b v σ = ScalarGates.unitCost v R₀ A₀
      (2 ^ (OperandPairs.orders hn y).taylor) (depth y₁) (depth y₂) jₑ jₑ)
    (hH : 1 ≤ commonHeight w₁.w P)
    (hmesh₁ : Real.log (depth y₁ : ℕ) ≤ rt.mesh * commonHeight w₁.w P)
    (hmesh₂ : Real.log (depth y₂ : ℕ) ≤ rt.mesh * commonHeight w₁.w P)
    (hframe : frameBound R₀ A₀ ≤ C₀) (hCr : 1 ≤ Cr)
    (hreg : regular.offset ≤ Cr * ((1 + 2 ^ (OperandPairs.orders hn y).taylor) * r.round.k i))
    (hcov : rt.Covers (r.round.k i) ((extra : ℝ) * Cr))
    (pay : ∀ y', AxisPaid x y₀ y' c.cost.growth (commonHeight w₁.w P)
        ((r.round.k i : ℝ) ^ y.1.exponent) (S y') ∧
      AxisCharge c.cost.growth (commonHeight w₁.w P) ((r.round.k i : ℝ) ^ y.1.exponent)
        (w₀.slope y') (S y') ∧
      AxisCharge c.cost.growth (commonHeight w₁.w P) ((r.round.k i : ℝ) ^ y.1.exponent)
        (regular.slope y') (S y'))
    (fits : (ResetEntry.banks Pₑ dₑ fit F qₑ hc Kₑ hz φ S
      (sharedFare extra (rampPrice (2 ^ (OperandPairs.orders hn y).taylor) y₁ y₂ jₑ R₀ w₀)
        regular) slot wind shift order x).Fits (P.two w₁.w) n j
      (a.plan.cutoff + Placements.fixedMargin (r.round.k i) c.η j /
        (units (P.two w₁.w) n j).R) a.plan.env) :
    c.Retained hn ν y τ ((ResetEntry.banks Pₑ dₑ fit F qₑ hc Kₑ hz φ S
      (sharedFare extra (rampPrice (2 ^ (OperandPairs.orders hn y).taylor) y₁ y₂ jₑ R₀ w₀)
        regular) slot wind shift order x).recast _ _) C₁ (C₂ + C₀) :=
  c.retained_recast hn ν y τ _ eD eh fits
    (ResetEntry.banks_rates_common Pₑ dₑ fit F qₑ hc Kₑ hz φ S slot wind shift order x
      (OperandPairs.orders hn y) rt paid hy hp hs extra y₁ y₂ jₑ R₀ A₀ w₀ regular hκ hm hcount
      h₁ h₂ hw hH hmesh₁ hmesh₂ hframe hCr hreg hcov pay)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- The ordinary depth estimate passes to a bank recast onto the design and length of the
table (trmean 190–222). -/
theorem common_recast {n j : ℕ} (hn : c.counts.start j ≤ n) (ν : Request (2 * f.π.a) d)
    (y : a.plan.Active) (τ : LogBound.Test) {D' : Design} {h' : ℕ}
    (A : Banks D' h' ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim))
    (eD : D' = c.table.design n j ν y τ) (eh : h' = c.counts.len n j ν y) {C₁ C₂ : ℝ}
    (common : Common A a.plan.env.F (commonHeight w₁.w P) y.1.exponent c.cost.growth C₁ C₂
      (OperandPairs.orders hn y)) :
    Common (A.recast (c.table.design n j ν y τ) (c.counts.len n j ν y)) a.plan.env.F
      (commonHeight w₁.w P) y.1.exponent c.cost.growth C₁ C₂ (OperandPairs.orders hn y) := by
  subst eD eh
  rwa [Banks.recast_self]

/-- **The ordinary test on the tail.** The actual banks pass the ordinary depth test at the
offsets fixed at issue, on an eventual tail of every label (trmean 190–222). This is the
half of `Retained` that does not depend on the sample. -/
def CommonOnTail
    (actual : ∀ n j ν y τ, τ ≠ LogBound.Test.H → P.Label →
      Banks (c.table.design n j ν y τ) (c.counts.len n j ν y)
        ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim))
    (offsets : ℕ → Request (2 * f.π.a) d → a.plan.Active → LogBound.Test → P.Label → ℝ × ℝ) :
    Prop :=
  ∀ j ν y τ (hτ : τ ≠ LogBound.Test.H) (ℓ : P.Label), ∀ᶠ n in atTop,
    ∀ hn : c.counts.start j ≤ n,
      Common (actual n j ν y τ hτ ℓ) a.plan.env.F (commonHeight w₁.w P) y.1.exponent
        c.cost.growth (offsets j ν y τ ℓ).1 (offsets j ν y τ ℓ).2 (OperandPairs.orders hn y)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- **Retained on the tail.** On the tail of `CommonOnTail`, an actual bank that fits with
the common margin is retained. -/
theorem retained_of_tail {actual offsets} (h : c.CommonOnTail actual offsets) (j : ℕ)
    (ν : Request (2 * f.π.a) d) (y : a.plan.Active) (τ : LogBound.Test)
    (hτ : τ ≠ LogBound.Test.H) (ℓ : P.Label) :
    ∀ᶠ n in atTop, ∀ hn : c.counts.start j ≤ n,
      (actual n j ν y τ hτ ℓ).Fits (P.two w₁.w) n j (a.plan.cutoff +
        Placements.fixedMargin (r.round.k i) c.η j / (units (P.two w₁.w) n j).R) a.plan.env →
      c.Retained hn ν y τ (actual n j ν y τ hτ ℓ) (offsets j ν y τ ℓ).1
        (offsets j ν y τ ℓ).2 :=
  (h j ν y τ hτ ℓ).mono fun _ hc hn fits => ⟨fits, hc hn⟩

end DirectCommon
end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
