import SectionConjecture.LogBound.TorusLevels.TrialInvoice
import SectionConjecture.LogBound.TorusLevels.SampleWindow
import SectionConjecture.LogBound.PriceChange.ResetHeat
import SectionConjecture.LogBound.TorusLevels.OriginalTrials

/-!
# The reset trial in the chart of the issued book

Trchoice 371–425. Supply both signs and the heat bound for the same
reset terminals as the issued list. Keep the original comparison price.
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
local instance resetReadingLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples

open Construction ProductDisks PassiveWindows ArchOutput
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance resetReadingDigit : Digit := ⟨2, Nat.prime_two⟩
local instance resetReadingArena : Arena.Facts := Arena.Facts.holds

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

local instance resetReadingSky : InterpolationSystem := recovery.sky
local instance resetReadingRecentering : GlobalRecentering := GlobalRecentering.holds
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
    (input : ∀ x, s.ResetDigits x)
    (hn : 0 < L₀ ν (s₀.alt ν k₀))
    (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal κ j)

local notation "book₀" => Entries.programs (Framed.issue v)
local notation "params₀" => PricePlan.params (PreparedPlan.plan a) i P
local notation "day₀" l:max => sel (u.index l)
local notation "perm₀" => Equiv.refl (Fin (L₀ ν (s₀.alt ν k₀)))
local notation "grid₀" => resetGridSource s input perm₀ hn he p hη

open Schanuel Schanuel.Presentation
local instance resetReadingSound : Presentation.Sound := Presentation.Sound.holds

local notation "cs₀" => PassiveWindows.programs (MarkedSource.a grid₀) perm₀

open Schanuel.Pairing
local instance resetReadingLattice : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

variable (φ₀ : v.issue.programs.Matching pool cloud)
    (hp : ∀ ν y, 0 < L₀ ν y) (hL : ∀ᶠ l in u.cloud, v.issue.programs.len (sel (u.index l)) j = L₀)
    {G₁ : Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok j)}
    {w₀ : ∀ i ν, UnitGrid.Torus p (G₁.dim i ν)}

open Plant.Readings (count)
open ProductDisks PassiveWindows OperandLetters

local notation "alt₀" => s₀.alt ν k₀
local notation "table₀" => v.frame.table lifts
local notation "pr₀" =>
  matchedCell cell (PricePlan.WindowPrograms.padded book₀ φ₀)

local notation "D₁" => Five.reading (FibreTable.five table₀ ν alt₀) k₀
local notation "f₀" b:arg => alignTerm p (gridMargin κ (η / 4) (η / 2) 0 j)
  (GatedTrees.Pair.term (OperandLetters.Design.pair D₁) (PeriodBounds.signal κ j) b)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- Install the grid in the original chart, with the two addresses,
the invoice, the two signed rows and the forward decay bound. -/
theorem Framed.reset_reading [CompleteSpace SpreadDescent]
    (scale : (r.round.k i : ℝ) = κ)
    (design : s.design = (((table₀).five ν (alt₀)).reading k₀))
    (marks : (v.issue.terms.marks j ν (alt₀) : ℕ) = count Γ mult (ν, k₀))
    {P₁ : ℕ} [NeZero P₁]
    (recv : Fin (L₀ ν (s₀.alt ν k₀)) → Reverse.Local (f₀ false) (f₀ true) P₁)
    (direct : ReceiverEvidence φ₀ cell hp hL ν k₀ G₁ w₀ true (fun i => (recv i).forward))
    (inverse : ReceiverEvidence φ₀ cell hp hL ν k₀ G₁ w₀ false (fun i => (recv i).backward))
    (samples : ∀ q : (s₀.mesh ν k₀).mesh.Q,
      let strike := PeriodBounds.signal κ j * (q : ℝ)
      WindowPrice.Samples u.cloud (fun f => ((cs₀) f).forward) strike
        (fun l => (trial (a := v.issue.programs) (s₀ := s₀) cell ν k₀ L₀ true q l).source) ∧
      WindowPrice.Samples u.cloud (fun f => ((cs₀) f).backward) strike
        (fun l => (trial (a := v.issue.programs) (s₀ := s₀) cell ν k₀ L₀ false q l).source))
    {T₀ : Type} (tail : T₀ → Volume.Decay)
    (decay : ∃ i, ∀ k, ArchDecay.Covered (tail i) ((pr₀).pair ν k₀).Rc ((cs₀) k).forward)
    {Q : Grouped z₀ κ (a.plan.params i P).privateDim}
    {z' : UnitAddTorus (Fin (a.plan.params i P).privateDim)}
    (hg : s.group = Q) (hz : s.z = z') :
    ∃ op : Volume.Operands.{1} (L₀ ν (alt₀)),
    ∃ t : MarkedSource Q j z' X op (η / 2) ξ,
      HEq t.lift (fun l => (Plant.Readings.entry Γ mult (ν, k₀) l).1) ∧ HEq t.e (perm₀) ∧
      (∀ᶠ l in u.cloud,
        Output.Family.weight (f₀ false) (f₀ true) Q.P = Output.Family.weight t.u t.v Q.P ∧
        (book₀).weight (day₀ l) j ν (alt₀) k₀ = Output.Family.weight (f₀ false) (f₀ true) Q.P) ∧
      letI := t.nz
      let run := PassiveWindows.programs t.a t.e
      ReceiverEvidence φ₀ cell hp hL ν k₀ G₁ w₀ true (fun i => (recv i).forward) ∧
      ReceiverEvidence φ₀ cell hp hL ν k₀ G₁ w₀ false (fun i => (recv i).backward) ∧
      (∀ q : (s₀.mesh ν k₀).mesh.Q,
        let strike := PeriodBounds.signal κ j * (q : ℝ)
        WindowPrice.Samples u.cloud (fun f => (run f).forward) strike
          (fun l => (trial (a := v.issue.programs) (s₀ := s₀) cell ν k₀ L₀ true q l).source) ∧
        WindowPrice.Samples u.cloud (fun f => (run f).backward) strike
          (fun l => (trial (a := v.issue.programs) (s₀ := s₀) cell ν k₀ L₀ false q l).source) ∧
        ∃ D N A : ℝ, 8 * D + 2 ≤ N ∧ (t.u.size + t.v.size : ℝ) + 2 ≤ N ∧ 0 ≤ A ∧
          ∀ f, (run f).forward.HeatedAt sam.c.large j D N A strike ∧
            (run f).backward.HeatedAt sam.c.large j D N A strike) ∧
      ∃ i, ∀ k, ArchDecay.Covered (tail i) ((pr₀).pair ν k₀).Rc (run k).forward := by
  subst Q z'
  refine ⟨_, grid₀, HEq.rfl, HEq.rfl, ?_, direct, inverse, ?_, decay⟩
  · have bill := v.trial_invoice (s₀ := s₀) (u := u) (L₀ := L₀) hη ν k₀ s hn he
      scale design marks hL
    filter_upwards [bill] with l hl
    exact ⟨hl.1.trans (s.resetGridSource_weight input perm₀ hn he p hη s.group.P).symm, hl.2⟩
  · intro q
    exact ⟨(samples q).1, (samples q).2, s.reset_heat input perm₀ hn he p hη (q : ℝ)⟩

end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
