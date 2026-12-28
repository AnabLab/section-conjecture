import SectionConjecture.LogBound.OperandCosts.SplitOffset
import SectionConjecture.LogBound.TorusLevels.BeltPairs

/-!
# Depth estimates at the actual price of the belt rows

The internal row has zero terminal price. On the lead row the fixed
part of the initial move trades against the seed offset. Only the
remaining part uses the moving-height allowance.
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

local instance depthAtBeltsSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid Topology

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
    {D₁ : OperandLetters.Design} (hd : pairDesign fit F q hc K hz = D₁)

open OperandCosts Scales
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

variable {m₀ : ℕ} (c : PriceBounds.Cutoffs k (Flags.Amplitude.dyadic m₀) i j)
    {g σ U V : ℝ}

local notation "cost₀" =>
  cutbackPrice η (fun x => HRead.moving (a.p x)) (fun x => HRead.scalar s (a.p x))
    a.b (fun _ => a.ξ) a.φ n i a.last

/-- One moving budget per mark, charged in the actual alphabet. -/
def pointCharge : GrowthBudget a.L a.depth :=
  Finset.univ.sup fun x =>
    ((a.p x).moving.chartBudget η (a.b x) a.φ n i).rename (Function.Embedding.refl _) a.depth

/-- Use the original cutback of the scalar program on every mark. -/
def seedCharge : GrowthBudget a.L a.depth :=
  Finset.univ.sup fun _ : a.A =>
    (s.scalarBudget a.φ n i (s.P.cutback s.d)).rename a.ξ a.depth

/-- The two charges are computed before installing the terminal action. -/
theorem cutback_split :
    cost₀ = a.pointCharge.merge (a.seedCharge.merge a.last) := rfl

variable (count : (Fintype.card a.Y : ℝ) ≤ env.F)
    (hp : a.pointCharge.offset ≤ U) (hs : a.seedCharge.offset ≤ V) (hg : 0 < g)

include count hp hs hg

set_option maxHeartbeats 400000 in
/-- On the common slots the internal comparison only needs the two
charges before the terminal step. -/
theorem atDesign_internal {H : ℝ} (hH : 0 < H) (last : a.last = 0)
    (pay : ∀ z, AxisCharge g H (k ^ σ) (a.pointCharge.slope z) (a.S z) ∧
      AxisCharge g H (k ^ σ) (a.seedCharge.slope z) (a.S z)) :
    OperandCosts.Common (a.atDesign hd).1 env.F H σ g U V c := by
  cases hd
  refine Charges.internal_common (A := (a.atDesign rfl).1) (c := c)
    a.pointCharge a.seedCharge count ?_ hp hs hk hg hH pay
  change cost₀ = a.pointCharge.merge a.seedCharge
  rw [a.cutback_split, last, GrowthBudget.merge_zero]

set_option maxHeartbeats 400000 in
/-- Use the unchanged terminal price in the actual bank. The fixed
part of the ramp increases the second offset. Time receives no ramp
allowance. Each of the four charges may use its own multiplier. -/
theorem atDesign_lead (band : Scales.Band) (α₀ : ℝ) (clock : a.Y)
    (motion regular : GrowthBudget a.L a.depth)
    (last : a.last = motion.merge regular)
    {U₀ : ℝ}
    (split : ∃ fixed moving : GrowthBudget a.L a.depth,
      motion = fixed.merge moving ∧ fixed.h = 0 ∧ moving.h = motion.h ∧
      fixed.offset ≤ U₀ ∧ moving.offset ≤
        g * (2 ^ c.moving * ordinary band k + Real.log (2 * 2 ^ c.moving)))
    (ht : regular.offset ≤ g * ((1 + 2 ^ c.taylor) * k))
    (pay : ∀ z : a.Y,
      let X := if z = clock then (1 : ℝ) else ordinary band k + ramp band k
      let Y := if z = clock then k ^ α₀ else k ^ σ
      (AxisCharge g X Y (a.pointCharge.slope z) (a.S z) ∧
        AxisCharge g X Y (a.seedCharge.slope z) (a.S z)) ∧
      AxisCharge g X Y (motion.slope z) (a.S z) ∧
      AxisCharge g X Y (regular.slope z) (a.S z)) :
    OperandCosts.Lead (a.atDesign hd).1 env.F band α₀ σ g U (V + U₀) c := by
  cases hd
  let A := (a.atDesign rfl).1
  have budget : A.s = a.pointCharge.merge (a.seedCharge.merge (motion.merge regular)) := by
    change cost₀ = _
    rw [a.cutback_split, last]
  obtain ⟨fixed, moving, eq, hf, hm, hfixed, hmoving⟩ := split
  let charge := Charges.of_split (A := A) (c := c) a.pointCharge a.seedCharge motion fixed moving regular
    count budget eq hp hs hfixed hmoving ht
  have pays (z : a.Y) :
      charge.Pays z (if z = clock then 1 else ordinary band k + ramp band k)
        (if z = clock then k ^ α₀ else k ^ σ) := by
    obtain ⟨⟨p₁, p₂⟩, p₃, p₄⟩ := pay z
    exact Charges.pays_of_split (A := A) (c := c) a.pointCharge a.seedCharge motion fixed moving regular
      count budget eq hp hs hfixed hmoving ht hf hm z p₁ p₂ p₃ p₄
  refine charge.lead hk hg {clock} ?_ ?_
  · intro z hz
    let y : a.Y := z
    have hy : y ≠ clock := hz
    simpa only [ite_eq_right hy] using pays y
  · intro z hz
    let y : a.Y := z
    have hy : y = clock := hz
    simpa only [ite_eq_left hy] using pays y

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
