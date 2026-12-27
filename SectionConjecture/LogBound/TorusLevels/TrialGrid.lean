import SectionConjecture.LogBound.TorusLevels.StableValues

/-!
# Signed trial readings from the original marked bank

Trmean 190–222 and trchoice 371–425. On a live cell take one bank
at the observed label before the strike and its direction. Both
orders and every strike see that same bank after the length transport.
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
local instance trialGridLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples

open Construction ProductDisks PassiveWindows ArchOutput
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance trialGridDigit : Digit := ⟨2, Nat.prime_two⟩
local instance trialGridArena : Arena.Facts := Arena.Facts.holds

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

variable {ns ds : ℕ} [NeZero ns] [NeZero ds]
    {A : a.plan.ProgramPlacements P hi (a.calendar i hi)
      ((v.frame.table lifts).prescription.instructions v.delay) ns ds}
    (q : A.Priced) {η : ℝ} (hη : 0 < η)
    (room : a.plan.ScoreRoom ((v.frame.table lifts).prescription.instructions v.delay) η)
    (cost : Prices a.plan i z₀ ((v.frame.table lifts).prescription.instructions v.delay).limit)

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
  {l₁ : ℕ} (hl : l₁ ∈ cell.S)

local notation "book₀" => Entries.programs (Framed.issue v)
local notation "params₀" => PricePlan.params (PreparedPlan.plan a) i P
local notation "day₀" => sel (u.index l₁)

set_option maxHeartbeats 400000 in
/-- The two signed observations for the same chart at every strike. -/
def Framed.OnTrial : Prop :=
  v.operands = q.fixedPairs hη room cost →
  ∀ (_stable : v.issue.programs.len day₀ j = L₀),
    let hn : (book₀).start j ≤ day₀ := (cell.live hl).2.choose
    let z := sample (augmented cloud ((book₀).rows.series pool)).batch.stage.setup sel u l₁ j₀
    let x := P.atArch w.w d params₀ z
    let y := s₀.alt ν k₀
    ∀ {D₀ : Design} {A₀ : Banks D₀ (L₀ ν y) ((params₀).ordinary + (params₀).privateDim)}
      (s₁ : GrowthBudget A₀.K A₀.e)
      (paid : A₀.Fits (P.two w.w) day₀ j
        (a.plan.cutoff + fixedMargin (r.round.k i) η j / (units (P.two w.w) day₀ j).R) a.plan.env),
      D₀ = ((v.frame.table lifts).prescription.instructions v.delay).design day₀ j ν y k₀ →
      HEq (A₀.reprice s₁) (A.main day₀ j hn ν y k₀ z.1.1.2.1) →
      ∀ (strike : (s₀.mesh ν k₀).mesh.Q) (dir : Bool) (f : Fin (L₀ ν y)),
        let rows := gridRows (c := params₀) (paid.price false) p (fixedMargin_pos hη (P.two w.w) j)
          a.plan.allowance ((book₀).weight day₀ j ν y k₀)
          (a.plan.strike_bound P (s₀.presc ν k₀ dir strike).strike) dir
        let b := trial cell ν k₀ L₀ dir strike l₁
        b.source.minus f = (rows.source params₀ false).values x f ∧
          b.source.plus f = (rows.source params₀ true).values x f

set_option maxHeartbeats 400000 in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Use the lead bank for both signs, including at the arc test. -/
theorem Framed.on_trial : v.OnTrial q hη room cost cell (L₀ := L₀) ν k₀ hl := by
  intro issued stable hn z x y D₀ A₀ s₁ paid he bank strike dir f
  let e := s₀.presc ν k₀ dir strike
  have eq := v.at_grid q hη room cost hn e z.1.1.2.1 s₁ paid issued
    (congrFun (congrFun stable ν) y) he bank x
  have h := trial_source cell ν k₀ hl stable dir strike f
  exact ⟨h.1.trans (eq false f), h.2.trans (eq true f)⟩

end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
