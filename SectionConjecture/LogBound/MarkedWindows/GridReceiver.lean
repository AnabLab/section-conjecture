import SectionConjecture.LogBound.MarkedWindows.OriginalReceiver
import SectionConjecture.LogBound.MarkedWindows.ReceiverGrid
import SectionConjecture.LogBound.JointPlan.Centres.FrameEnergy
import SectionConjecture.LogBound.PriceChange.GridTerms

/-!
# The paid receiver on the original frame and common grid

Trchoice 348–425 and trmark 68–83. Keep the same profile and the
actual position permutation. The grid changes only the scores, using
the last quarter of the receiver allowance. The reference energy is
read on the presentation which supplies the full probes.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedWindows

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec Lifts.finite

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

open EndpointFlags
open TorusActions FourierFrames OrderedBounds
open scoped Kronecker

open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan
open Schanuel.Window (belt rack)
open FrequencySlots

open Schanuel.Circuit ValuedAction
open ValuedScan (scan)
open PhysicalWindows
open Schanuel.Pairing

attribute [local instance] Row.ne EndpointFlags.Paths.group

variable [OperatorBounds]
local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

open ArcCharts
open Schanuel.Circuit FlagTests TapCoordinates
open PeriodBounds.ExactCosts VolumeComparison Arith
open scoped EmbeddingLaw
open TestedSelection
open Polylogarithm FinalReturns
open Volume SignalReadings

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {pr : ℕ} [Fact pr.Prime] {Dr : Roof qbar Set.univ}
    {β : ChargeScale ℕ} (g : PriceSelection.Fountain pr)
    (v : ∀ j, Warm (JointSampling.prime pr) (β.t j)) (s : ℕ → Side)
    {X : Type} [MetricSpace X] (R : Ingress Z K h d) (n : ℕ)

attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

local instance : Finite (diagram R n).registers.AB := inferInstanceAs (Finite (Register Z K))

variable (q : S.O → S.S → MonomialWeights S.Q)
    (w : S.O → I → MonomialWeights S.Q) (r : Z.inputs.α → MonomialWeights S.Q)
    (hq : ∀ o z, Independent i (q o z)) (hw : ∀ o z, Independent i (w o z))
    (hi : ∀ z, S.sel z ≠ i) (hd : S.D - 1 ≤ d₀)

open Planning Construction Hubs UnitGrid JointPlan

open FlagReceivers


open SeedEstimates.ArchSlice.MarkedArray.Installation

variable {m : ℕ} {σ : ℝ}

set_option maxHeartbeats 400000 in
/-- The rounded receivers of the five tests, in the exact form used
by `WindowPrograms.original_trials`. -/
def LeafRows.GridReceiver : Prop :=
  ∀ {D : Lifts h d} {i₀ : ℕ} {P : ℕ} [NeZero P]
    {τ : ℕ → ℕ} {L : Type}
    (F : LeafRows D i₀ b K (tape b q w r) i P β s (fun j => g.deluge.lift.up (v j)) X R n
      (m + 4) τ L)
    (e : Equiv.Perm (Fin (F.M * P))) (Ls : FlagTests.Lease Dr (JointSampling.prime pr) trivial)
    (_hv : ∀ᶠ j in β.U, v j ∈ Ls.good (β.step j) (β.t j))
    {m₀ t : ℝ} (scale : ℕ → ℕ) (index : ℕ)
    (_hm : 0 ≤ m₀) (_hu : 0 ≤ scale index * ((scale index : ℝ) / 2) * t)
    (_ht : ∀ j, β.step j = VolumeComparison.tick (τ j))
    {κ : ℝ} (hk : 2 ≤ κ) (_hσ : 0 < σ)
    (fr : JointPlan.Frame Z.shape h d) (band ε : ℝ)
    (_levels : n = (Z.shape.format band).levels ε)
    (_length : K.len = (fr.common.band (scale index)).len)
    (_order : Nat.card R.allowed = Nat.card (fr.common.view (scale index)).raw)
    {α : Test → Type} {f g' : ∀ z, Term (α z)} (B : ∀ z l, (F.rows l).Program (f z) (g' z))
    {l : ℕ} {width : Test → ℕ} [∀ z, NeZero (width z)]
    (hlen : l = F.M * P) (hP : ∀ z, width z = P) (hn : 0 < l),
    let ρ := (PriceRows.units hk 0 m).R
    let δ := gridMargin κ (σ / 4) (σ / 2) 0 m
    let Y := fr.presentation scale band ε index
    let k := scale index
    (∀ z, Paid F.rows z (B z)
      (window (environment β g v s) (2 * (n + 4)) m₀ (k * ((k : ℝ) / 2) * t) β.step
        (TapDistances.step s (fun y => g.deluge.lift.up (v y)))) ρ (3 * σ / 4)) →
    ReceiverFields (fun z => ValuedWindow.operands
      (fun k => (alignLocal hlen (hP z) (relList F.rows F.order e z
        (fun l => (B z l).onGrid pr δ) F.calculation) k).forward)
      hn (PriceRows.units hk 0 m).R_pos) σ (fun z =>
      RaySizes.raw k ((k : ℝ) / 2) t (m + 4) *
      RaySizes.energy (Y.registers.reference z) (2 * (Y.s + 4)))

set_option maxHeartbeats 400000 in
include hq hw hi hd in
/-- Rounding uses the source step and leaves the receiver transport
and the reference energy unchanged. -/
theorem LeafRows.grid_receiver :
    GridReceiver (m := m) (σ := σ) (b := b) (i := i) (Dr := Dr) (X := X) g v s R n q w r := by
  intro D i₀ P nz τ L F e Ls hv m₀ t scale index hm hu ht κ hk hσ fr band ε levels length order
    α f g' B l width wide hlen hP hn ρ δ Y k pay
  have hd₀ : 0 < δ := (gridMargin_half hσ hk 0 m).1
  have fee : 3 * σ / 4 * ρ + δ ≤ σ * ρ := by
    change 3 * σ / 4 * PeriodBounds.signal κ m +
      (σ / 2 - σ / 4) * PeriodBounds.signal κ m ≤ σ * PeriodBounds.signal κ m
    exact le_of_eq (by ring)
  exact LeafRows.original_receivers g v s R n q w r hq hw hi hd F e Ls hv hm hu ht
    (PriceRows.units hk 0 m).R_pos Y (fr.energy_diagram R n scale band ε index levels length order)
    (fun z l => (B z l).onGrid pr δ) hlen hP hn
    (fun z => (pay z).onGrid pr hd₀ (by positivity) (PriceRows.units hk 0 m).R_pos fee)

end
end SectionConjecture.LogBound.MarkedWindows
