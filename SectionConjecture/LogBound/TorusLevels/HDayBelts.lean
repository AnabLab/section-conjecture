import SectionConjecture.LogBound.PriceChange.BeltDepths
import SectionConjecture.LogBound.TorusLevels.HDays
import SectionConjecture.LogBound.PriceChange.BeltPosition

/-!
# Install both H lists at the prescribed length

The labels for the packet and the trace both use the positions of the original rows.
No ordering of a receiver, strike or mesh address is chosen here (trmean 190–268).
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
local instance actualHDaysLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance actualHDaysDigit : Digit := ⟨2, Nat.prime_two⟩
local instance actualHDaysArena : Arena.Facts := Arena.Facts.holds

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

open OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Flags HodgeBounds.DiagramBounds BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical OAI.Analysis.Harmonic

local instance actualHDaysSky : InterpolationSystem := recovery.sky
attribute [local instance] WindowErrors.Arch.nonzero
open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

open SeedEstimates SeedEstimates.ArchSlice
open OperandSheets CostedLists PriceRows MarkedCatalogue
open OperandLetters PlacementMean RowLaws InternalSheets TraceCharts
open MovingGates SignedSamples Pivot

variable {Δ : Type} [Fintype Δ] {r₀ : ℕ} {charge : ℝ}

variable {B₀ : Type} [Fintype B₀] {ι₁ : B₀ → Type} [∀ z, Finite (ι₁ z)]
    {J₀ α₀ η' : ℝ} {v : Moving ι₁ (r.round.k i : ℝ) J₀ α₀} {η : ℝ}
    {s₀ : SeedEstimates.Program (r.round.k i : ℝ) η' J₀ α₀}
    {m₀ : ℕ} {M : Reg ℕ} {w₀ : ℕ} [NeZero w₀] {d₀ : ℕ → ℕ} [∀ i, NeZero (d₀ i)]
    {R₀ : Type} {m₁ m₂ : Menu} {hm : v.prep.meal.menu = m₁} {hm' : s₀.prep.meal.menu = m₂}
    {t₁ C₂ ζ : ℝ} {r₁ : R₀ → List ℝ}
    {fit : Fits (Sum.elim (pairSites (r.round.k i : ℝ) m₁ m₂) r₁) t₁}
    {F₀ : SignalTerms.Tree R₀} {q₂ : ℕ} {hc₂ : 0 < C₂} {K₂ : ℝ} {hz : 0 < ζ}
    {D₀ : DigitLayout (v.page η m₀) M (scalarPage s₀ m₀)
      (pairSites (r.round.k i : ℝ) m₁ m₂) r₁}
    {hw : (Reg.prod (v.page η m₀) (M.prod (scalarPage s₀ m₀))).Dyadic}

namespace HDay

/-- Instantiate the prescribed design on both lists of physical rows. -/
def ofBelts (a : PreparedPlan r E B t w₁ z₀) (hi : a.plan.threshold ≤ i)
    (P : Packet r E D B U.W t i w₁.w.q)
    (T₀ : Prescriptions (2 * f.π.a) d a.plan.Active) (η₀ : ℝ) (n j : ℕ)
    (ν : Request (2 * f.π.a) d) (y₀ : a.plan.Active)
    (b : BeltAxes Δ (a.plan.params i P).ordinary (a.plan.params i P).privateDim
      r₀ y₀.1.val.val.1 charge)
    (design : pairDesign fit F₀ q₂ hc₂ K₂ hz = (T₀.instructions 0).design n j ν y₀ .H)
    (lead inside : P.Label → BeltRows v η s₀ m₀ M w₀ d₀ hm hm' fit F₀ q₂ hc₂ K₂ hz D₀ hw
      n (a.plan.params i P)
      ((a.plan.issuedCounts P hi (a.calendar i hi) (T₀.instructions 0)).len n j ν y₀)
      (P.two w₁.w) j a.plan.cutoff (Placements.fixedMargin (r.round.k i) η₀ j) a.plan.env)
    (arc : ∀ ℓ, (lead ℓ).Position b y₀.1.exponent (Function.Embedding.refl _) shared)
    (common : ∀ ℓ, (inside ℓ).Position b y₀.1.exponent shared (Function.Embedding.refl _)) :
    HDay a hi P T₀ η₀ Δ r₀ charge n j ν y₀ where
  lead ℓ := (lead ℓ).atDesign design
  inside ℓ := (inside ℓ).atDesign design
  axes := b
  arc ℓ := (arc ℓ).label (T₀.instructions 0) ν y₀ design
  common ℓ := (common ℓ).label (T₀.instructions 0) ν y₀ design

open OperandCosts Scales

set_option maxHeartbeats 400000 in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Both depths use the same offsets. Only the moving row consumes the terminal
ramp, and only its fixed part contributes to the second offset. -/
theorem ofBelts_paid (a : PreparedPlan r E B t w₁ z₀) (hi : a.plan.threshold ≤ i)
    (P : Packet r E D B U.W t i w₁.w.q)
    (T₀ : Prescriptions (2 * f.π.a) d a.plan.Active) (η₀ : ℝ) (n j : ℕ)
    (ν : Request (2 * f.π.a) d) (y₀ : a.plan.Active)
    (b : BeltAxes Δ (a.plan.params i P).ordinary (a.plan.params i P).privateDim
      r₀ y₀.1.val.val.1 charge)
    (design : pairDesign fit F₀ q₂ hc₂ K₂ hz = (T₀.instructions 0).design n j ν y₀ .H)
    (lead inside : P.Label → BeltRows v η s₀ m₀ M w₀ d₀ hm hm' fit F₀ q₂ hc₂ K₂ hz D₀ hw
      n (a.plan.params i P)
      ((a.plan.issuedCounts P hi (a.calendar i hi) (T₀.instructions 0)).len n j ν y₀)
      (P.two w₁.w) j a.plan.cutoff (Placements.fixedMargin (r.round.k i) η₀ j) a.plan.env)
    (arc : ∀ ℓ, (lead ℓ).Position b y₀.1.exponent (Function.Embedding.refl _) shared)
    (common : ∀ ℓ, (inside ℓ).Position b y₀.1.exponent shared (Function.Embedding.refl _))
    (hn : rawStart a hi P T₀ j ≤ n) (ℓ : P.Label)
    {g U₁ U₂ U₃ : ℝ} (hg : 0 < g) (hH : 0 < commonHeight w₁.w P)
    (card : (Fintype.card (RoleSlots.Arc Δ) : ℝ) ≤ a.plan.env.F)
    (hpA : (lead ℓ).pointCharge.offset ≤ U₁) (hsA : (lead ℓ).seedCharge.offset ≤ U₂)
    (hpB : (inside ℓ).pointCharge.offset ≤ U₁) (hsB : (inside ℓ).seedCharge.offset ≤ U₂ + U₃)
    (clock : (lead ℓ).Y) (motion regular : GrowthBudget (lead ℓ).L (lead ℓ).depth)
    (lastA : (lead ℓ).last = motion.merge regular) (lastB : (inside ℓ).last = 0)
    (split : ∃ fixed moving : GrowthBudget (lead ℓ).L (lead ℓ).depth,
      motion = fixed.merge moving ∧ fixed.h = 0 ∧ moving.h = motion.h ∧
      fixed.offset ≤ U₃ ∧ moving.offset ≤
        g * (2 ^ (OperandPairs.orders hn y₀).moving * ordinary r.window.toBand (r.round.k i) +
          Real.log (2 * 2 ^ (OperandPairs.orders hn y₀).moving)))
    (ht : regular.offset ≤ g * ((1 + 2 ^ (OperandPairs.orders hn y₀).taylor) * (r.round.k i : ℝ)))
    (payA : ∀ z : (lead ℓ).Y,
      let X := if z = clock then (1 : ℝ) else
        ordinary r.window.toBand (r.round.k i) + ramp r.window.toBand (r.round.k i)
      let Y := if z = clock then (r.round.k i : ℝ) ^ (y₀.1.val.val.1 : ℝ)
        else (r.round.k i : ℝ) ^ y₀.1.exponent
      (AxisCharge g X Y ((lead ℓ).pointCharge.slope z) ((lead ℓ).S z) ∧
        AxisCharge g X Y ((lead ℓ).seedCharge.slope z) ((lead ℓ).S z)) ∧
      AxisCharge g X Y (motion.slope z) ((lead ℓ).S z) ∧
      AxisCharge g X Y (regular.slope z) ((lead ℓ).S z))
    (payB : ∀ z : (inside ℓ).Y,
      let H := commonHeight w₁.w P
      let Y := (r.round.k i : ℝ) ^ y₀.1.exponent
      AxisCharge g H Y ((inside ℓ).pointCharge.slope z) ((inside ℓ).S z) ∧
      AxisCharge g H Y ((inside ℓ).seedCharge.slope z) ((inside ℓ).S z)) :
    (ofBelts a hi P T₀ η₀ n j ν y₀ b design lead inside arc common).Paid hn g ℓ
      (U₁, U₂ + U₃) := by
  have cardA : (Fintype.card (lead ℓ).Y : ℝ) ≤ a.plan.env.F := by
    rw [← Fintype.card_congr (arc ℓ).order]
    exact card
  have cardB : (Fintype.card (inside ℓ).Y : ℝ) ≤ a.plan.env.F := by
    rw [← Fintype.card_congr (common ℓ).order]
    exact (Nat.cast_le.mpr (Fintype.card_le_of_injective _ shared.injective)).trans card
  exact ⟨(lead ℓ).atDesign_lead design (OperandPairs.orders hn y₀) cardA hpA hsA hg
      r.window.toBand y₀.1.val.val.1 clock motion regular lastA split ht payA,
    (inside ℓ).atDesign_internal design (OperandPairs.orders hn y₀) cardB hpB hsB hg
      hH lastB payB⟩

end HDay
end DirectCommon
end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
