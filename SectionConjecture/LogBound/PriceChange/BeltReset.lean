import SectionConjecture.LogBound.PriceChange.ResetEquality
import SectionConjecture.LogBound.TorusLevels.BeltPairs
import SectionConjecture.LogBound.OperandSheets.RegisteredPhysical

/-!
# The repriced arithmetic H bank at the recorded layout

Trmean 23–35 and 190–222. Only the supplied terminal actions must
agree with the scheduled units and moving permutations. The terminal
units used to form the underlying list are overwritten in lastRows.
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

local instance beltResetSky : InterpolationSystem := recovery.sky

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
local notation "bank₀" => hBank v η s n M P d fit F q hc K hz D hw i

set_option maxHeartbeats 400000 in
/-- A reset and a scalar schedule on the raw occurrence at this position. -/
def resetActions : Fin N → Bool → (Block (bank₀).bank.W.gen.portLayout a.Y a.L)ˣ :=
  FixedPorts.issuedReset (v.page η n) M (scalarPage s n) i P d (design₀)
    (fun l => (D.digits l).padded) (fun l => (D.digits l).config hw)
    (fun l => (D.digits l).order) t (VolumeComparison.tick i)
    (fun f => units₀ (a.order f).1)
    (fun f => v.activeReset η n i (ρ (a.order f).1))

set_option maxHeartbeats 400000 in
/-- The raw reset packet specialized to this HRead family. -/
def resetRaw : Banks (design₀) N (c₀.ordinary + c₀.privateDim) :=
  arithmeticResetBanks η (fun j => HRead.moving (a.p j)) (fun j => HRead.scalar s (a.p j))
    n M P d (fun _ => hm) (fun _ => hm') fit F q hc K hz (fun _ => D) (fun _ => hw)
    i a.b (fun _ => a.ξ) a.φ units₀ a.S a.last a.slot a.wind a.shift a.order ρ

set_option maxHeartbeats 400000 in
private theorem final_form (T : Fin N → Bool → (Block (bank₀).bank.W.gen.portLayout a.Y a.L)ˣ) :
    lastRows (c₀ := c₀) v η s n M P d hm hm' fit F q hc K hz D hw i
      a.p a.b a.φ units₀ a.S a.last a.slot a.wind a.shift a.order a.ξ T =
    FixedPorts.assemble a.φ a.S
      (cutbackPrice η (fun j => (a.p j).moving) (fun j => (a.p j).scalar s)
        a.b (fun _ => a.ξ) a.φ n i a.last) a.slot a.wind a.shift (fun f =>
      let pp := (a.order f).2
      FixedPorts.pack (b := (bank₀).bank)
        ⟨⟨hMotion v η s n M P d hm hm' fit F q hc K hz D hw i a.p a.b
          (fun _ => a.ξ) a.φ (a.order f).1, (bank₀).prep pp⟩, T f,
          (bank₀).present pp, (bank₀).future pp, (bank₀).disjoint pp⟩) := rfl

set_option maxHeartbeats 400000 in
/-- The original list uses its supplied final actions on both orders.
The unit array used as an intermediate argument of lastRows is arbitrary. -/
theorem reset_atDesign {D₁ : OperandLetters.Design} (hd : design₀ = D₁)
    (finals : a.T = a.resetActions units₀ ρ) :
    HEq (a.resetRaw units₀ ρ) (a.atDesign hd).val := by
  cases hd
  apply heq_of_eq
  have h := congrArg (lastRows (c₀ := c₀) v η s n M P d hm hm' fit F q hc K hz D hw i
    a.p a.b a.φ a.u a.S a.last a.slot a.wind a.shift a.order a.ξ) finals.symm
  refine Eq.trans ?_ h
  trans lastRows (c₀ := c₀) v η s n M P d hm hm' fit F q hc K hz D hw i
    a.p a.b a.φ units₀ a.S a.last a.slot a.wind a.shift a.order a.ξ (a.resetActions units₀ ρ)
  · unfold resetRaw arithmeticResetBanks
    rfl
  · exact (a.final_form units₀ _).trans (a.final_form a.u _).symm

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

set_option maxHeartbeats 400000 in
/-- Compare the raw registration and the repriced bank of the successful
cell. The stable length is the only length conversion used here. -/
theorem registered_reset {h d₀ L₀ : ℕ} {Y₀ : Type}
    (T : Instructions h d₀ Y₀) (ν : Request h d₀) (y : Y₀)
    (hd : design₀ = T.design i j ν y .H) (len : N = L₀)
    (finals : a.T = a.resetActions units₀ ρ)
    {physical : Banks (design₀) L₀ (c₀.ordinary + c₀.privateDim)}
    (issued : HEq physical (a.resetRaw units₀ ρ)) :
    ∃ paid : physical.Fits hk i j (cap + δ / (units hk i j).R) env,
      HEq ((a.atDesign hd).2.registered T ν y .H).block (paid.price false).block :=
  Banks.Fits.registered_physical T ν y .H (a.atDesign hd).2 hd len rfl
    (a.reset_atDesign units₀ ρ hd finals) issued

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
