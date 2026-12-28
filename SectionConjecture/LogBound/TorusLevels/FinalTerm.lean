import SectionConjecture.LogBound.TorusLevels.ResetTrial
import SectionConjecture.LogBound.TorusLevels.BeltPairs
import SectionConjecture.LogBound.PriceChange.TerminalCharge
import SectionConjecture.LogBound.PriceChange.SplitTerminal
import SectionConjecture.LogBound.OperandSheets.RegisteredPhysical

/-!
# Payment of the terminal gate on a successful cell

Trchoice 65–107 and 348–425. Identify the entire bank with the
issued one before taking the registered block. Keep its charge and
the units of the selected schedule together.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandSheets

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open scoped Classical

open PriceRows MarkedCatalogue CostedLists SignedSamples

variable {D : Design} {h o : ℕ}

namespace Banks.Fits

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {k M : ℝ} {b j : ℕ} {E : Envelope} {hk : 2 ≤ k}
    {d₀ d : ℕ} {Y : Type} (T : Instructions d₀ d Y)
    (ν : Request d₀ d) (y : Y) (t : LogBound.Test)
    {A : Banks (T.design b j ν y t) h o} (a : A.Fits hk b j M E)

/-- The observed bank itself may serve as the common witness
once its length has been identified with the issued one. -/
private theorem registered_on_bank {L : ℕ} {M' k' : ℝ} (hk' : 2 ≤ k') (scale : k = k')
    {physical : Banks D L o} (design : D = T.design b j ν y t)
    (len : h = L) (margin : M = M') (issued : HEq physical A) :
    ∃ paid : physical.Fits hk' b j M' E,
      HEq (a.registered T ν y t).block (paid.price false).block := by
  subst k' L
  exact a.registered_physical T ν y t design rfl margin issued HEq.rfl

end Banks.Fits
end
end SectionConjecture.LogBound.OperandSheets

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
  {sl : l.Multiple} {D : sl.Ring c}
  {B : Disk l.T ℂ_[p]} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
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
local instance finalTermLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples

open Construction ProductDisks PassiveWindows ArchOutput
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance finalTermDigit : Digit := ⟨2, Nat.prime_two⟩
local instance finalTermArena : Arena.Facts := Arena.Facts.holds

namespace PreparedPlan

variable {U : Opens D} {w : Working U} {z₀ : Regime} {a : PreparedPlan r E B t w z₀}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w.w.q}
  {n j : ℕ}

open PricePlan OperandLetters OperandSheets OperandCosts PricePlan.Placements
open OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

attribute [local instance] Banks.finite Banks.field Banks.number
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {E₁ : Type} [CommRing E₁] [Nontrivial E₁] {lifts : ℕ+}
    (v : a.Framed E₁ lifts i hi P d Y)

variable {η : ℝ} (hη : 0 < η)
    (room : a.plan.ScoreRoom ((v.frame.table lifts).prescription.instructions v.delay) η)

open Volume Flags RecoveredTables Prescribed.Strikes PricePlan.WindowPrograms
attribute [local instance] PricePlan.WindowPrograms.finite

variable {N : ℕ} {ε : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (a.plan.params i P) Y N}
  {s₀ : v.issue.programs.rows.Strikes j ε} {hr : v.issue.programs.rows.LossReads pool cloud}
  {sel : ℕ → ℕ}
  {u : ((augmented cloud (v.issue.programs.rows.series pool)).batch.stage.T.retain
    sel).experiment.Outcome}
  {j₀ c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}
  {hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : v.issue.programs.rows.start j ≤ n,
    ∀ z, Success cloud (v.issue.programs.rows.series pool) j (n := n) z → s₀.Fits hr c₀ n hn}
  (cell : (s₀.menu hr hsel hok hsq hf).Cell)
  {L₀ : Request (2 * f.π.a) d → v.issue.programs.alts j → ℕ}
  (ν : Request (2 * f.π.a) d) (k₀ : LogBound.Test)

open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Schanuel.ThermalPrice BoundaryCosts PriceChange
open SeedEstimates.ArchSlice MarkedArray.Installation
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet Classical

local instance finalTermSky : InterpolationSystem := recovery.sky
local instance finalTermRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full BoundaryCosts.Sampling.full Arena.Facts.holds
attribute [local instance] WindowErrors.Arch.nonzero

variable {Z : Type} {H : Z → Type} [∀ z, Fintype (H z)]
    {κ μ J α G₀ : ℝ} {T : ∀ l, Thermal (VolumeComparison.tick ((sel ∘ u.index) l))}
    {Γ : Type} [Fintype Γ] [Nonempty Γ] {mult : Request (2 * f.π.a) d → LogBound.Test → ℕ+}
    {sam : ThermalSamples.Sample κ u.cloud (sel ∘ u.index) T} [sam.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws sam.c.fuel.C)]
    {ι : ∀ z, H z → Type} [∀ z b, Finite (ι z b)]
    {e : Request (2 * f.π.a) d → LogBound.Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (mult ν j) → Z}
    {V : MarkedArray sam ι z₀ μ J α e G₀ M entry} {X : Γ → ℝ} {ξ : ℝ}

    (s : MarkedArray.Installation V (ν, k₀) j (a.plan.params i P).privateDim
      (L₀ ν (s₀.alt ν k₀)) X (η / 4) ξ)
    {Y₁ K : Type} [Fintype Y₁] [Field K] [NumberField K]
    (input : ∀ j, s.ResetDigits j)
    (route : ChartRoute V (ν, k₀) Y₁ K ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim))

local notation "book₀" => Entries.programs (Framed.issue v)
local notation "params₀" => PricePlan.params (PreparedPlan.plan a) i P
local notation "day₀" l:max => sel (u.index l)
local notation "perm₀" => Equiv.refl (Fin (L₀ ν (s₀.alt ν k₀)))

attribute [local irreducible] Scales.Band.alternatives Scales.Band.fractions

open TerminalBudget ScalarSteps

local notation "ins₀" => Prescriptions.instructions (FibreTable.prescription (v.frame.table lifts)) v.delay
local notation "alt₀" => s₀.alt ν k₀

variable (hn : 0 < L₀ ν (s₀.alt ν k₀))
    (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal κ j)
local notation "grid₀" => resetGridSource s input perm₀ hn he p hη

include room in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- Every strike in both directions uses the terminal units of the
registered schedule. Use the actual reindexed bank at each draw,
with the separate cost of its time component at H. -/
theorem Framed.scheduled_reset_sources [DecidableEq Y₁]
    (scale : (r.round.k i : ℝ) = κ)
    (margin : ∀ n, v.operands.margin n j = fixedMargin κ η j)
    (stable : ∀ᶠ l in u.cloud, v.issue.programs.len (day₀ l) j = L₀)
    (thermal : ∀ l, T l = decode _ (u.sample l).1)
    (angle : s.z = Planning.angle
      (augmented cloud ((book₀).rows.series pool)).batch.stage.setup sel u j₀)
    (slots : s.AtChartSlots route u.phase.1.2.2.1 u.phase.1.1)
    (design : s.design = ((v.frame.table lifts).five ν (s₀.alt ν k₀)).reading k₀)
    (ht : s.p.T ≤ a.plan.env.F)
    (hd : 8 * s.dimension + 2 ≤ a.plan.env.F)
    {R₀ : ℝ} (allow : 10 * gateAllowance s.m₀ + 5 * gateAllowance s.m₁ + R₀ ≤ a.plan.env.F)
    (main : ∀ n, (book₀).start j ≤ n → P.Label →
      a.plan.FittedAt P hi (a.calendar i hi) (ins₀) η n j ν (alt₀) k₀)
    (issued : ∀ n h ℓ, HEq (v.operands.main n j h ν (alt₀) k₀ ℓ).block
      ((main n h ℓ).2.registered (ins₀) ν (alt₀) k₀).block)
    (schedule : ∀ᶠ l in u.cloud, ∀ hl : l ∈ cell.S,
      let h : (book₀).start j ≤ day₀ l := (cell.live hl).2.choose
      ∃ (steps : ∀ b, s.Scheduled l b K route.p) (last : GrowthBudget K route.p),
        (∀ b, (steps b).Reads (route.port u.phase.1.1 s.z u.phase.1.2.2.1)) ∧
        s.TerminalCharge route steps last R₀ ∧
        HEq ((s.resetBanks input route l (s.scheduledUnits steps) perm₀ last).reprice
          (s.cutbackPrice route l last)) (main (day₀ l) h u.phase.1.2.1).val) :
    ∀ strike : (s₀.mesh ν k₀).mesh.Q,
      let run := PassiveWindows.programs (grid₀).a perm₀
      WindowPrice.Samples u.cloud (fun f => (run f).forward) (PeriodBounds.signal κ j * strike)
        (fun l => (trial cell ν k₀ L₀ true strike l).source) ∧
      WindowPrice.Samples u.cloud (fun f => (run f).backward) (PeriodBounds.signal κ j * strike)
        (fun l => (trial cell ν k₀ L₀ false strike l).source) := by
  refine v.reset_sources hη room cell ν k₀ s input route hn he scale margin stable thermal
    angle slots design ht hd allow ?_
  have days : ∀ᶠ l in u.cloud, s.orders.start ≤ day₀ l := by
    have h : ∀ᶠ n in sam.c.pod.b.U, s.orders.start ≤ n :=
      sam.c.free (eventually_ge_atTop _)
    rw [sam.filter] at h
    exact ThermalSamples.days.mp h
  filter_upwards [days, stable, schedule] with l h₀ len step hl
  intro y₁ h
  obtain ⟨d₁, last, read, charge, eq⟩ := step hl
  obtain ⟨pit, paid⟩ := charge.payment h₀ read
  refine ⟨d₁, last, read, pit, paid, ?_⟩
  have hd : s.design = (ins₀).design (day₀ l) j ν (alt₀) k₀ := design
  have hn := congrFun (congrFun len ν) (alt₀)
  obtain ⟨f₀, reg⟩ := Banks.Fits.registered_on_bank (ins₀) ν (alt₀) k₀
    (main (day₀ l) h u.phase.1.2.1).2 sam.c.large scale hd hn
    (congrArg (fun k' => a.plan.cutoff + fixedMargin k' η j / PeriodBounds.signal k' j) scale) eq
  exact ⟨f₀, (issued (day₀ l) h u.phase.1.2.1).trans reg⟩

end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
