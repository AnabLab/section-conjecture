import SectionConjecture.LogBound.FullRows.TupleRadius
import SectionConjecture.LogBound.PriceChange.BeltRates

/-!
# The shared price of a compiled H row

Trmean 190–255. Specialize the common score at the observation itself,
then lower it to each original wire, keeping the rounded radii.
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

local instance commonChargeSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice ShearCalibration AnnularComparison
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

variable {N : ℕ}

variable {v η s n M P d hm hm' fit F q hc K hz D hw i}
    {c₀ : RowLaws.Parameters} {hk : 2 ≤ k} {j : ℕ} {cap δ strike : ℝ} {env : Envelope}
    {ι₀ : Type}

open Arith PadicSchanuel.LocalWeights PeriodBounds.ExactCosts VolumeComparison.PriceSelection
open scoped EmbeddingLaw

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

/-- Restrict the common block charge to the input of its two rows. -/
theorem shared_input {N₁ o₁ p₀ : ℕ} [Fact p₀.Prime] [HasFullValueGroup]
    {pool : Fountain p₀} {u₀ : c₀.Λ} {q₁ : ℝ} (A : MarkedRows hk i j N₁ q₁ o₁)
    (F : FrostTest c₀ (A.suite false) pool u₀) (ω : qbar →+* ℂ_[p₀])
    (hs : RowMean.safe (blockBudget A.s A.t A.R) (units hk i j) A.S (c₀.weight u₀)
      (JointSampling.prime p₀) (ω.comp A.ι)) (y : A.L) :
    A.s.h (JointSampling.prime p₀) (ω.comp A.ι) y < F.W y / 2 :=
  ((le_blockBudget A.s A.t A.R).2.2 (JointSampling.prime p₀) (ω.comp A.ι) y).trans_lt
    (F.shared_half (ω := ω) hs y)

namespace BeltRows

set_option maxHeartbeats 400000 in
/-- The price on the common suite is enough at every repeated position. -/
theorem common_wire_half
    (a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
  {p₀ : ℕ} [Fact p₀.Prime] [HasFullValueGroup] (hδ : 0 < δ)
  (dir : Bool) (norm weight : ℝ) (hq : |strike| ≤ cap) {pool : Fountain p₀} {u₀ : c₀.Λ}
    (g : FrostTest c₀ ((((a.compiled p₀ hδ dir).marked norm weight hq)).suite false) pool u₀) (ω : qbar →+* ℂ_[p₀])
    (safe : RowMean.safe (blockBudget (((a.compiled p₀ hδ dir).marked norm weight hq)).s (((a.compiled p₀ hδ dir).marked norm weight hq)).t (((a.compiled p₀ hδ dir).marked norm weight hq)).R)
      (units hk i j) (((a.compiled p₀ hδ dir).marked norm weight hq)).S (c₀.weight u₀) (JointSampling.prime p₀) (ω.comp (((a.compiled p₀ hδ dir).marked norm weight hq)).ι))
    (x : a.A) (t : B × Fin v.N) (y : ((a.p x).moving.r t).A) :
    (((a.p x).moving.r t).wireBudget a.φ (TensorBand.tone k η n i)).h (JointSampling.prime p₀) (ω.comp a.φ) y <
      g.W ((a.b x).wire t y) / 2 :=
  (hChart_strict v η s n i a.p a.b a.φ a.last a.ξ x
    (place := (JointSampling.prime p₀)) ω (r₀ := fun z => g.W z / 2) (shared_input (((a.compiled p₀ hδ dir).marked norm weight hq)) g ω safe)).2 t y

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
