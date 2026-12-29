import SectionConjecture.LogBound.PriceChange.BeltPacket
import SectionConjecture.LogBound.PriceChange.ResetEntry

/-!
# From the collected entries to the priced bank

Trchoice 348–425 and trmean 190–222. Compare complete occurrences at
the issued ordinal before passing to the registered main block.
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

local instance beltEntrySky : InterpolationSystem := recovery.sky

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

/-- The actual two programs at one slot on this collected bank. -/
def programs (x : a.A) : EntryPrograms k J α :=
  entryPrograms (a.p x).moving ((a.p x).scalar s)

/-- This same number field covers the moving routes and their inputs
and the fixed scalar preparation. -/
theorem programs_over (x : a.A) : (a.programs x).Over a.φ :=
  ⟨a.routes x, a.cover, a.inputs x⟩

/-- The layout, both embeddings, the actual scalar unit and the final
change for this occurrence, before copying it over the windows. -/
def occurrence (x : a.A) : ResetEntry k J α η n M i m m' r a.Y a.L :=
  resetEntry (a.p x).moving ((a.p x).scalar s) hm hm' D hw (a.b x) a.ξ (units₀ x) (ρ x)

set_option maxHeartbeats 400000 in
/-- Use the joint reading and chart identity at the assigned mark.
Only the actual terminal units and the moving change at this mark enter. -/
theorem occurrence_eq (x : a.A) (z : HRead v) (b : z.moving.Chart a.Y)
    (h : (⟨z, b⟩ : Σ r : HRead v, r.moving.Chart a.Y) = ⟨a.p x, a.b x⟩) :
    resetEntry z.moving (z.scalar s) hm hm' D hw b a.ξ (units₀ x) (ρ x) =
      a.occurrence units₀ ρ x :=
  congrArg (fun t : Σ r : HRead v, r.moving.Chart a.Y =>
    resetEntry t.1.moving (t.1.scalar s) hm hm' D hw t.2 a.ξ (units₀ x) (ρ x)) h

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

set_option maxHeartbeats 400000 in
/-- Apply the bank comparison with the actual data of each occurrence.
Neither the two schedules nor the point substitutions are chosen again. -/
theorem registered_entries {h d₀ L₀ : ℕ} {Y₀ : Type}
    (T : Instructions h d₀ Y₀) (ν : Request h d₀) (y : Y₀)
    (hd : design₀ = T.design i j ν y .H) (len : N = L₀)
    (finals : a.T = a.resetActions units₀ ρ)
    (first : ∀ f, index (packetOrder size marks f).1 = (a.order f).1)
    (second : ∀ f, (packetOrder size marks f).2 = (a.order f).2)
    (x : Fin C₁ → ResetEntry k J α η n M i m m' r a.Y a.L)
    (entries : ∀ j, x j = a.occurrence units₀ ρ (index j))
    {physical : Banks (design₀) L₀ (c₀.ordinary + c₀.privateDim)}
    (issued : HEq physical (ResetEntry.banks P d fit F q hc K hz a.φ a.S a.last
      a.slot a.wind a.shift (packetOrder size marks) x)) :
    ∃ paid : physical.Fits hk i j (cap + δ / (units hk i j).R) env,
      HEq ((a.atDesign hd).2.registered T ν y .H).block (paid.price false).block := by
  refine a.registered_packet units₀ ρ size marks index T ν y hd len finals first second ?_
  have ex : x = fun j => a.occurrence units₀ ρ (index j) := funext entries
  subst x
  exact issued

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
