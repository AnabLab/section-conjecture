import SectionConjecture.LogBound.PriceChange.BeltEntry
import SectionConjecture.LogBound.PriceChange.BeltObservation

/-!
# The issued H block at the observed embedding

Trmean 190–253 and trchoice 348–425. An installed row is indexed
by a lift and a marking. Pull its observed chart back to the original
occurrence before comparing with the registered block.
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

local instance observedEntrySky : InterpolationSystem := recovery.sky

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

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

set_option maxHeartbeats 400000 in
/-- Compare the bank of the installed charts at this observation to
the original registration. The observed readings use the original
terminal actions, and the packet order identifies both projections. -/
theorem registered_at_observation {h d₀ L₀ : ℕ} {Y₀ : Type}
    (T : Instructions h d₀ Y₀) (ν : Request h d₀) (y : Y₀)
    (hd : design₀ = T.design i j ν y .H) (len : N = L₀)
    (finals : a.T = a.resetActions units₀ ρ)
    (first : ∀ f, index (packetOrder size marks f).1 = (a.order f).1)
    (second : ∀ f, (packetOrder size marks f).2 = (a.order f).2)
    (p : Fin C₁ → HRead v) (b : ∀ j, (p j).moving.Chart a.Y)
    (same : ∀ j, HRead.SameUnits hm η n i a.φ a.depth
      ⟨p j, b j⟩ ⟨a.p (index j), a.b (index j)⟩)
    {physical : Banks (design₀) L₀ (c₀.ordinary + c₀.privateDim)}
    (issued : HEq physical (ResetEntry.banks P d fit F q hc K hz a.φ a.S a.last
      a.slot a.wind a.shift (packetOrder size marks) (fun j =>
        resetEntry (p j).moving ((p j).scalar s) hm hm' D hw (b j) a.ξ
          (units₀ (index j)) (ρ (index j))))) :
    ∃ paid : physical.Fits hk i j (cap + δ / (units hk i j).R) env,
      HEq ((a.atDesign hd).2.registered T ν y .H).block (paid.price false).block := by
  let r := fun x => p (index.symm x)
  let q₁ := fun x => b (index.symm x)
  have h (x : a.A) : HRead.SameUnits hm η n i a.φ a.depth
      ⟨r x, q₁ x⟩ ⟨a.p x, a.b x⟩ := by
    have step (y : Fin C₁) (z : a.A) (e : index y = z) : HRead.SameUnits hm η n i a.φ
        a.depth ⟨p y, b y⟩ ⟨a.p z, a.b z⟩ := e ▸ same y
    exact step _ _ (index.apply_symm_apply x)
  rw [← a.observed_atDesign r q₁ h hd]
  refine (a.observed r q₁ h).registered_entries units₀ ρ size marks index T ν y hd len
    finals first second _ ?_ issued
  intro j
  exact congrArg (fun t => resetEntry (p t).moving ((p t).scalar s) hm hm' D hw (b t) a.ξ
    (units₀ (index j)) (ρ (index j))) (index.symm_apply_apply j).symm

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
