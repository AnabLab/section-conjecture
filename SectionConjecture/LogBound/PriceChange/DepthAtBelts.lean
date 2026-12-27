import SectionConjecture.LogBound.PriceChange.WirePit
import SectionConjecture.LogBound.TorusLevels.BeltPairs
import SectionConjecture.LogBound.PriceChange.WireDepth
import SectionConjecture.LogBound.OperandCosts.SplitOffset

/-!
# Numerical charges on the direct H belts

Trchoice 34–107, trmean 190–222. Work on each physical alphabet
before identifying its design with the prescription. The two banks
can have different variables, depth orders and number fields.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.RoleSlots.Depths

/-- Unit-multiplier depth floors for the two direct orders. These
include the scalar auxiliary coordinate and the unused ramp axes.
The Taylor lower bound on the image of a wire alone omits them. -/
theorem belt_floors {Δ : Type} (d : Depths) {k s g : ℝ}
    (hk : 1 ≤ k) (hs : s ≤ 1) (hg : 1 ≤ g)
    (hm : k ^ s ≤ g * d.Sm.val) (hS : k ^ s ≤ g * d.Ss.val)
    (hu : k ^ s ≤ g * d.auxiliary.val)
    (hd : 1 ≤ g * d.deep.val) (hδ : 1 ≤ g * d.delta.val)
    (he : 1 ≤ g * d.error.val) (ht : 1 ≤ g * d.time.val) :
    (∀ x : Common Δ, k ^ s ≤ g * d.common k s x) ∧
    (∀ x : Arc Δ, x ≠ RoleSlots.time → k ^ s ≤ g * d.arc k s x) ∧
    k ^ d.a ≤ g * d.arc k s (RoleSlots.time : Arc Δ) := by
  have hk₀ := zero_le_one.trans hk
  have lin {q : ℝ} (h : 1 ≤ g * q) : k ^ s ≤ g * (q * k) := by
    rw [← mul_assoc]
    exact (Real.rpow_le_self_of_one_le hk hs).trans (le_mul_of_one_le_left hk₀ h)
  have sample := le_mul_of_one_le_left (Real.rpow_nonneg hk₀ s) hg
  have inside : ∀ x : Common Δ, k ^ s ≤ g * d.common k s x := by
    rintro (x | x)
    · rcases x with _ | (_ | _)
      · exact hS
      · exact hm
      · exact sample
    · rcases x with z | ((_ | _) | _)
      · exact lin hδ
      · exact lin hd
      · exact sample
      · exact hu
  refine ⟨inside, ?_, ?_⟩
  · rintro ((_ | x) | x) hx
    · exact (hx rfl).elim
    · exact lin he
    · exact inside x
  · change k ^ d.a ≤ g * (d.time.val * k ^ d.a)
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (Real.rpow_nonneg hk₀ d.a) ht

end SectionConjecture.LogBound.PriceChange.RoleSlots.Depths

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

/-- A raw-day form of the moving pole estimate. A common cap on the
fixed fares suffices even when the field, observation and wire change
each day. Apply to each wire in HRead.beltPoint_pit with r = tick i. -/
theorem Wire.raw_pole {k η G : ℝ} (hk : 1 < k) (he : 0 < η) (hG : 0 ≤ G)
    (n : ℕ) (M : ℝ) :
    ∀ᶠ i in atTop, ∀ {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
      (p : Wire L ℓ σ) {K : Type} [Field K] [NumberField K] (φ : K →+* qbar),
      ((30 * p.r.n * (p.C + 1) : ℕ) : ℝ) * ℓ.S false ≤ G * k →
      ℓ.S false * p.gateFare.1 ≤ M →
      VolumeComparison.tick i * (p.wireBudget φ (TensorBand.tone k η n i)).pit p.W ≤
        (1 + 4 * G) * η * PeriodBounds.signal k n := by
  have h₀ := zero_lt_one.trans hk
  have hs := PeriodBounds.signal_pos hk n
  have ht := VolumeComparison.tick_tendsto.mul_const M
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (mul_pos he hs)),
    ModeEstimates.tones_step hk he n] with i hi htones
  intro L ℓ σ p K _ _ φ paid fixed
  exact p.pole_of_tone h₀ hG (p.wireBudget φ (TensorBand.tone k η n i)) p.gateFare.1
    (p.wireBudget_pole φ _) paid
    ((mul_le_mul_of_nonneg_left fixed (VolumeComparison.tick_pos i).le).trans hi) htones.2.le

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
    (point seed : GrowthBudget a.L a.depth) {g σ U V : ℝ}

local notation "cost₀" =>
  cutbackPrice η (fun x => HRead.moving (a.p x)) (fun x => HRead.scalar s (a.p x))
    a.b (fun _ => a.ξ) a.φ n i a.last

set_option maxHeartbeats 400000 in
/-- Use HRead.cutback_eq for form, and the two charges on the actual
common slots for pay. This is independent of the lead alphabet. -/
theorem atDesign_internal
    (count : (Fintype.card a.Y : ℝ) ≤ env.F)
    (form : cost₀ = point.merge (seed.merge a.last))
    (hp : point.offset ≤ U) (hs : seed.offset ≤ V) (hg : 0 < g)
    {H : ℝ} (hH : 0 < H) (last : a.last = 0)
    (pay : ∀ z, AxisCharge g H (k ^ σ) (point.slope z) (a.S z) ∧
      AxisCharge g H (k ^ σ) (seed.slope z) (a.S z)) :
    OperandCosts.Common (a.atDesign hd).1 env.F H σ g U V c := by
  cases hd
  refine Charges.internal_common (A := (a.atDesign rfl).1) (c := c)
    point seed count ?_ hp hs hk hg hH pay
  exact form.trans (congrArg (point.merge ·) (by rw [last, GrowthBudget.merge_zero]))

set_option maxHeartbeats 400000 in
/-- Use the unchanged terminal price in the actual bank. The fixed
part of the ramp increases the second offset. Time receives no ramp
allowance. Each of the four charges may use its own multiplier. -/
theorem atDesign_lead
    (count : (Fintype.card a.Y : ℝ) ≤ env.F)
    (form : cost₀ = point.merge (seed.merge a.last))
    (hp : point.offset ≤ U) (hs : seed.offset ≤ V) (hg : 0 < g)
    (band : Scales.Band) (α₀ : ℝ) (clock : a.Y)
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
      (AxisCharge g X Y (point.slope z) (a.S z) ∧
        AxisCharge g X Y (seed.slope z) (a.S z)) ∧
      AxisCharge g X Y (motion.slope z) (a.S z) ∧
      AxisCharge g X Y (regular.slope z) (a.S z)) :
    OperandCosts.Lead (a.atDesign hd).1 env.F band α₀ σ g U (V + U₀) c := by
  cases hd
  let A := (a.atDesign rfl).1
  have budget : A.s = point.merge (seed.merge (motion.merge regular)) := by
    change cost₀ = _
    rw [form, last]
  obtain ⟨fixed, moving, eq, hf, hm, hfixed, hmoving⟩ := split
  let charge := Charges.of_split (A := A) (c := c) point seed motion fixed moving regular
    count budget eq hp hs hfixed hmoving ht
  have pays (z : a.Y) :
      charge.Pays z (if z = clock then 1 else ordinary band k + ramp band k)
        (if z = clock then k ^ α₀ else k ^ σ) := by
    obtain ⟨⟨p₁, p₂⟩, p₃, p₄⟩ := pay z
    exact Charges.pays_of_split (A := A) (c := c) point seed motion fixed moving regular
      count budget eq hp hs hfixed hmoving ht hf hm z p₁ p₂ p₃ p₄
  refine charge.lead hk hg {clock} ?_ ?_
  · intro z hz
    change z ≠ clock at hz
    have hpay := pays z
    split_ifs at hpay with h
    · exact (hz h).elim
    · exact hpay
  · intro z hz
    change z = clock at hz
    have hpay := pays z
    split_ifs at hpay with h
    · exact hpay
    · exact (h hz).elim

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
