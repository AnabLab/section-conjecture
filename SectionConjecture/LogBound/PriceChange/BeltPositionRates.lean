import SectionConjecture.LogBound.PriceChange.BeltPosition
import SectionConjecture.LogBound.PriceChange.BeltDepths
import SectionConjecture.LogBound.PriceChange.RatesArc

/-!
# Packet rates on the two issued H lists

Charge time at height one and use the common price on every other arc
coordinate. The role of each coordinate is read from the placement of
the actual belt, including the embedding of the common alphabet.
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

local instance beltRatesSky : InterpolationSystem := recovery.sky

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
    {t C₁ ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C₁) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)

variable {v η s n M P d hm hm' fit F q hc K hz D hw i}
    {c₀ : RowLaws.Parameters} {hk : 2 ≤ k} {j N : ℕ} {cap δ : ℝ} {env : Envelope}
    {Δ : Type}

namespace BeltRows

variable (a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env)
    {r₀ : ℕ} {α₀ charge : ℝ}
    (b : RoleSlots.BeltAxes Δ c₀.ordinary c₀.privateDim r₀ α₀ charge)
    (σ : ℝ) {I : Type} (leg : I ↪ RoleSlots.Arc Δ) (both : RoleSlots.Common Δ ↪ I)

namespace Position

open OperandCosts RoleSlots

variable {a b σ} {rt : PacketRates} {g H C₀ : ℝ} (paid : rt.Paid k g)
    (hC₀ : 0 < C₀) (hs : σ ≤ 1) (hSs : b.dep.Ss.val = C₀ * k)
    (hSm : b.dep.Sm.val = C₀ * k) (haux : b.dep.auxiliary.val = C₀ * k)
    (hfloor : rt.floor ≤ b.dep.pitchFloor C₀) (hH : 1 ≤ H)

include paid hC₀ hs hSs hSm haux hfloor hH in
/-- The moving and scalar slopes of the inside list use the same height. -/
theorem common_rates (pos : a.Position b σ shared (Function.Embedding.refl _))
    (covers : ∀ z, rt.Covers k ((a.pointCharge.slope z + 1) / H) ∧
      rt.Covers k ((a.seedCharge.slope z + 1) / H)) (z : a.Y) :
    AxisCharge g H (k ^ σ) (a.pointCharge.slope z) (a.S z) ∧
    AxisCharge g H (k ^ σ) (a.seedCharge.slope z) (a.S z) := by
  obtain ⟨y, rfl⟩ := pos.order.surjective z
  rw [pos.depth]
  have charge := fun {u : ℝ} (h : rt.Covers k ((u + 1) / H)) =>
    b.dep.rates_axisCharge rt paid hC₀ (one_le_two.trans hk) hs hSs hSm haux hfloor hH h y
  exact ⟨charge (covers _).1, charge (covers _).2⟩

variable [DecidableEq Δ]
    (pos : a.Position b σ (Function.Embedding.refl _) shared)
    (he : rt.floor ≤ b.dep.error.val) (ht : rt.floor ≤ b.dep.time.val)

include paid hC₀ hs hSs hSm haux hfloor hH he ht in
/-- Slope payment at the registered arc coordinate, with the time exponent
of the same belt axes that enter the issued block. -/
theorem arc_rate (z : a.Y) {u : ℝ}
    (cover : rt.Covers k ((u + 1) / (if z = pos.order RoleSlots.time then 1 else H))) :
    AxisCharge g (if z = pos.order RoleSlots.time then 1 else H)
      (if z = pos.order RoleSlots.time then k ^ α₀ else k ^ σ) u (a.S z) := by
  obtain ⟨y, rfl⟩ := pos.order.surjective z
  simp only [pos.order.injective.eq_iff] at cover ⊢
  rw [pos.depth]
  have bound := b.dep.rates_arcCharge rt paid hC₀ (one_le_two.trans hk) hs hSs hSm haux hfloor he ht
    hH y cover
  rw [b.exponent] at bound
  exact bound

include paid hC₀ hs hSs hSm haux hfloor hH he ht in
/-- The four payments required by the lead bank at one physical coordinate. -/
theorem arc_rates (motion regular : GrowthBudget a.L a.depth)
    (covers : ∀ z : a.Y,
      let X := if z = pos.order RoleSlots.time then 1 else H
      rt.Covers k ((a.pointCharge.slope z + 1) / X) ∧
      rt.Covers k ((a.seedCharge.slope z + 1) / X) ∧
      rt.Covers k ((motion.slope z + 1) / X) ∧
      rt.Covers k ((regular.slope z + 1) / X)) (z : a.Y) :
    let X := if z = pos.order RoleSlots.time then 1 else H
    let Y := if z = pos.order RoleSlots.time then k ^ α₀ else k ^ σ
    (AxisCharge g X Y (a.pointCharge.slope z) (a.S z) ∧
      AxisCharge g X Y (a.seedCharge.slope z) (a.S z)) ∧
    AxisCharge g X Y (motion.slope z) (a.S z) ∧
    AxisCharge g X Y (regular.slope z) (a.S z) := by
  obtain ⟨hp, hseed, hm₀, hr⟩ := covers z
  have pay := fun {u : ℝ}
    (h : rt.Covers k ((u + 1) / (if z = pos.order RoleSlots.time then 1 else H))) =>
    pos.arc_rate paid hC₀ hs hSs hSm haux hfloor hH he ht z h
  exact ⟨⟨pay hp, pay hseed⟩, pay hm₀, pay hr⟩

end Position
end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
