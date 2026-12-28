import SectionConjecture.LogBound.PriceChange.BeltReset
import SectionConjecture.LogBound.PriceChange.ResetIndex
import SectionConjecture.LogBound.CatalogueLevels.PacketOrder

/-!
# Reset lists on the copied occurrence alphabet

Trchoice 371–425. Use the received raw length and the copied
mark count at every window. Both directions keep the actual last
actions and the scalar budget attached to their mark.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical OAI.Analysis.Harmonic

local instance beltPacketSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue
open OperandLetters PlacementMean RowLaws InternalSheets TraceCharts Topology
open MovingGates SignedSamples Pivot TraceRows

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)
    (n : ℕ) (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)


variable {v η s n M P d hm hm' fit F q hc K hz D hw i}
    {c₀ : RowLaws.Parameters} {hk : 2 ≤ k} {j N : ℕ} {cap δ : ℝ} {env : Envelope}

namespace BeltRows

variable (a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
    (units₀ : a.A → Air a.Y a.L (M i × scalarPage s n i))
    (ρ : a.A → Equiv.Perm v.Y)

local notation "design₀" => pairDesign fit F q hc K hz
open Plant.Readings (packetOrder)

variable {B₁ C₁ : ℕ} (size : N = B₁ * P) (marks : B₁ = C₁) (index : Fin C₁ ≃ a.A)

set_option maxHeartbeats 400000 in
/-- The array on the original marks, before substituting the design. -/
def onPacket : Banks (design₀) N (c₀.ordinary + c₀.privateDim) :=
  arithmeticResetBanks η (fun j => HRead.moving (a.p (index j)))
    (fun j => HRead.scalar s (a.p (index j)))
    n M P d (fun _ => hm) (fun _ => hm') fit F q hc K hz (fun _ => D) (fun _ => hw)
    i (fun j => a.b (index j)) (fun _ => a.ξ) a.φ (fun j => units₀ (index j))
    a.S a.last a.slot a.wind a.shift (packetOrder size marks) (fun j => ρ (index j))

set_option maxHeartbeats 400000 in
/-- Replacing the packet alphabet by the order recorded at issue
leaves the complete arithmetic bank unchanged. -/
theorem onPacket_eq
    (first : ∀ f, index (packetOrder size marks f).1 = (a.order f).1)
    (second : ∀ f, (packetOrder size marks f).2 = (a.order f).2) :
    a.onPacket units₀ ρ size marks index = a.resetRaw units₀ ρ :=
  arithmeticResetBanks_reindex η (fun j => HRead.moving (a.p j))
    (fun j => HRead.scalar s (a.p j)) n M P d (fun _ => hm) (fun _ => hm')
    fit F q hc K hz (fun _ => D) (fun _ => hw) i a.b (fun _ => a.ξ) a.φ units₀
    a.S a.last a.slot a.wind a.shift a.order ρ index (packetOrder size marks) first second

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

set_option maxHeartbeats 400000 in
/-- Supply the registered-block comparison for `Framed.reset_sources`
from the bank identified by `Readings.reset_on_packet`. -/
theorem registered_packet {h d₀ L₀ : ℕ} {Y₀ : Type}
    (T : Instructions h d₀ Y₀) (ν : Request h d₀) (y : Y₀)
    (hd : design₀ = T.design i j ν y .H) (len : N = L₀)
    (finals : a.T = a.resetActions units₀ ρ)
    (first : ∀ f, index (packetOrder size marks f).1 = (a.order f).1)
    (second : ∀ f, (packetOrder size marks f).2 = (a.order f).2)
    {physical : Banks (design₀) L₀ (c₀.ordinary + c₀.privateDim)}
    (issued : HEq physical (a.onPacket units₀ ρ size marks index)) :
    ∃ paid : physical.Fits hk i j (cap + δ / (units hk i j).R) env,
      HEq ((a.atDesign hd).2.registered T ν y .H).block (paid.price false).block :=
  a.registered_reset units₀ ρ T ν y hd len finals
    (issued.trans (heq_of_eq (a.onPacket_eq units₀ ρ size marks index first second)))

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
