import SectionConjecture.LogBound.TorusLevels.TrialSamples
import SectionConjecture.LogBound.TorusLevels.MatchedWindows
import SectionConjecture.LogBound.WindowPrice.HeatedLimit

/-!
# Source terms and limits at the two prices on an issued cell

Trmean 239–253 and trchoice 371–425. Use both orders of the same
grid source. Reordering the receiver at H does not change either
source program. The estimates here are the source and infinite
inputs of the two aligned row comparisons.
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
local instance trialLimitsLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples

open Construction ProductDisks PassiveWindows ArchOutput
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance trialLimitsDigit : Digit := ⟨2, Nat.prime_two⟩
local instance trialLimitsArena : Arena.Facts := Arena.Facts.holds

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

local instance trialLimitsSky : InterpolationSystem := recovery.sky
local instance trialLimitsRecentering : GlobalRecentering := GlobalRecentering.holds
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
local instance trialLimitSound : Presentation.Sound := Presentation.Sound.holds

local notation "cs₀" => PassiveWindows.programs (MarkedSource.a grid₀) perm₀

set_option maxHeartbeats 400000 in
/-- Inspect the windows at both strikes with their true clipping
floors, and the original width of the mesh. -/
def Framed.TrialHeat (D₀ N₀ A₀ : ℝ) : Prop :=
  8 * D₀ + 2 ≤ N₀ ∧ ((grid₀).u.size + (grid₀).v.size : ℝ) + 2 ≤ N₀ ∧ 0 ≤ A₀ ∧
  ∀ q : (s₀.mesh ν k₀).mesh.Q, ∀ f,
    (cs₀ f).forward.HeatedAt sam.c.large j D₀ N₀ A₀ (PeriodBounds.signal κ j * q) ∧
    (cs₀ f).backward.HeatedAt sam.c.large j D₀ N₀ A₀ (PeriodBounds.signal κ j * q)

variable (φ₀ : v.issue.programs.Matching pool cloud)

set_option maxHeartbeats 400000 in
/-- The two original source lists at their matched price, with
eventually bounded internal entries along this cloud. -/
def Framed.TrialLimits : Prop :=
  ∀ q : (s₀.mesh ν k₀).mesh.Q,
    let Rc := ((matchedCell cell ((book₀).padded φ₀)).pair ν k₀).Rc
    let run := cs₀
    let forward := trial cell ν k₀ L₀ true q
    let backward := trial cell ν k₀ L₀ false q
    WindowPrice.Samples u.cloud (fun f => (run f).forward) (Rc * q) (fun l => (forward l).source) ∧
    WindowPrice.Samples u.cloud (fun f => (run f).backward) (Rc * q) (fun l => (backward l).source) ∧
    (∀ f, ValuedWindow.Limited u.cloud (fun l => (forward l).source.minus f)) ∧
    ∀ f, ValuedWindow.Limited u.cloud (fun l => (backward l).source.minus f)

open Schanuel.Pairing

omit [HasFullValueGroup] in
private theorem both_limits {α : Type} {x y : Term α} {n : ℕ} {p k D N A Rc q : ℝ}
    {hk : 2 ≤ k} {j : ℕ} {U : Ultrafilter ℕ}
    {c : Fin n → WindowPrice.Reading x y p} {d : Fin n → WindowPrice.Reading y x p}
    (z w : ℕ → Signed.Block n)
    (sc : Rc = PeriodBounds.signal k j)
    (hD : 8 * D + 2 ≤ N) (hn : (x.size + y.size : ℝ) + 2 ≤ N) (hA : 0 ≤ A)
    (samples : WindowPrice.Samples U c (PeriodBounds.signal k j * q) (fun l => (z l).source) ∧
      WindowPrice.Samples U d (PeriodBounds.signal k j * q) (fun l => (w l).source))
    (heat : ∀ f, (c f).HeatedAt hk j D N A (PeriodBounds.signal k j * q) ∧
      (d f).HeatedAt hk j D N A (PeriodBounds.signal k j * q)) :
    WindowPrice.Samples U c (Rc * q) (fun l => (z l).source) ∧
    WindowPrice.Samples U d (Rc * q) (fun l => (w l).source) ∧
    (∀ f, ValuedWindow.Limited U (fun l => (z l).source.minus f)) ∧
    ∀ f, ValuedWindow.Limited U (fun l => (w l).source.minus f) := by
  subst Rc
  have rev : (y.size + x.size : ℝ) + 2 ≤ N := by rw [add_comm (y.size : ℝ)]; exact hn
  exact ⟨samples.1, samples.2,
    WindowPrice.Samples.heated (z := z) samples.1 (fun f => (heat f).1) hD hn hA,
    WindowPrice.Samples.heated (z := w) samples.2 (fun f => (heat f).2) hD rev hA⟩

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- Specialize the uniform control to every sampled strike. -/
theorem Framed.trial_limits {D₀ N₀ A₀ : ℝ} (scale : (r.round.k i : ℝ) = κ)
    (samples : v.TrialSources hη cell ν k₀ s hn he)
    (heat : v.TrialHeat hη ν k₀ s hn he D₀ N₀ A₀) :
    v.TrialLimits hη cell ν k₀ s hn he φ₀ := by
  intro q Rc run forward backward
  have sc : Rc = PeriodBounds.signal κ j :=
    (matched_scales scale (matchedCell cell ((book₀).padded φ₀)) ν k₀).2
  exact both_limits (c := fun f => (run f).forward) (d := fun f => (run f).backward)
    (q := q) (hk := sam.c.large) forward backward sc heat.1 heat.2.1 heat.2.2.1
    (samples q) (heat.2.2.2 q)

end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
