import SectionConjecture.LogBound.TorusLevels.TrialComparison
import SectionConjecture.LogBound.TorusLevels.TrialLimits

/-!
# The two matched comparisons of one original trial

Trchoice 371–425 and trmean 239–253. The arithmetic reading is
the signed reading of the one installed panel, before taking
copies. The receiving side has the same length and uses one
local program for both directions.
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
local instance trialRowsLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples

open Construction ProductDisks PassiveWindows ArchOutput
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance trialRowsDigit : Digit := ⟨2, Nat.prime_two⟩
local instance trialRowsArena : Arena.Facts := Arena.Facts.holds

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

local instance trialRowsSky : InterpolationSystem := recovery.sky
local instance trialRowsRecentering : GlobalRecentering := GlobalRecentering.holds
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
    (hn : 0 < L₀ ν (s₀.alt ν k₀))
    (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal κ j)

local notation "book₀" => Entries.programs (Framed.issue v)
local notation "params₀" => PricePlan.params (PreparedPlan.plan a) i P
local notation "day₀" l:max => sel (u.index l)
local notation "perm₀" => Equiv.refl (Fin (L₀ ν (s₀.alt ν k₀)))
local notation "grid₀" => gridSource s perm₀ hn he p hη

open Schanuel Schanuel.Presentation
local instance trialRowsSound : Presentation.Sound := Presentation.Sound.holds

local notation "cs₀" => PassiveWindows.programs (MarkedSource.a grid₀) perm₀

open Schanuel.Pairing
local instance trialRowsLattice : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

variable (φ₀ : v.issue.programs.Matching pool cloud)
    (hp : ∀ ν y, 0 < L₀ ν y) (hL : ∀ᶠ l in u.cloud, v.issue.programs.len (sel (u.index l)) j = L₀)
    {G₁ : Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok j)}
    {w₀ : ∀ i ν, UnitGrid.Torus p (G₁.dim i ν)}
    {A₁ : Type} {f₁ f₂ : Term A₁} {P₁ : ℕ} [NeZero P₁]
    (recv : Fin (L₀ ν (s₀.alt ν k₀)) → Reverse.Local f₁ f₂ P₁)

set_option maxHeartbeats 400000 in
/-- The direct and inverse row fields of the matched cell in
`WindowPrograms.original_trials`. -/
def Framed.TrialRows (G₁ : Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok j))
    (w₀ : ∀ i ν, UnitGrid.Torus p (G₁.dim i ν)) : Prop :=
  let pr := (matchedCell cell ((book₀).padded φ₀)).pair ν k₀
  let run := cs₀
  ∀ q : (s₀.mesh ν k₀).mesh.Q,
    Nonempty (ValuedWindow.Rows G₁ j₀ w₀ ν k₀
      (alignedTrial φ₀ cell ν k₀ L₀ true q)
      (fun i => (recv i).forward) (fun i => (run i).forward) (pr.Rp * q) (pr.Rc * q)) ∧
    Nonempty (ValuedWindow.Rows G₁ j₀ w₀ ν k₀
      (alignedTrial φ₀ cell ν k₀ L₀ false q)
      (fun i => (recv i).backward) (fun i => (run i).backward) (pr.Rp * q) (pr.Rc * q))

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- Both orders use the same selected cell, calendar, receiver
matching and complex source. -/
theorem Framed.trial_rows [CompleteSpace SpreadDescent]
    (direct : ReceiverEvidence φ₀ cell hp hL ν k₀ G₁ w₀ true (fun i => (recv i).forward))
    (inverse : ReceiverEvidence φ₀ cell hp hL ν k₀ G₁ w₀ false (fun i => (recv i).backward))
    (limits : v.TrialLimits hη cell ν k₀ s hn he φ₀) :
    v.TrialRows hη cell ν k₀ s hn he φ₀ recv G₁ w₀ := by
  intro q
  let run := cs₀
  exact ⟨trial_comparison φ₀ cell hp hL ν k₀ true _ (fun i => (run i).forward)
      direct (fun k => (limits k).1) (fun k => (limits k).2.2.1) q,
    trial_comparison φ₀ cell hp hL ν k₀ false _ (fun i => (run i).backward)
      inverse (fun k => (limits k).2.1) (fun k => (limits k).2.2.2) q⟩

end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
