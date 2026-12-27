import SectionConjecture.LogBound.PriceChange.IssuedSlotsBelt

/-!
# The two substitutions on the full issued H alphabet

Trperiod 982–1013, trmean 190–268. The lower depth for the Taylor
test is needed on the image of each moving wire only. In particular,
it does not constrain the two scalar variables or the ramps.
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

local instance beltDepthSky : InterpolationSystem := recovery.sky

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

variable {layout : RoleSlots.Slots Δ c₀.ordinary c₀.privateDim}
    {wind : RoleSlots.Arc Δ → ℕ+} {shift : RoleSlots.Arc Δ → Circle}
    {ord : RoleSlots.Orders} {dep : RoleSlots.Depths} {σ : ℝ}

namespace RoleView

variable {a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw i c₀ N hk j cap δ env}
    (C : a.RoleView layout wind shift ord dep σ)

open RoleSlots

include C in
/-- The active axes are the prescribed sample and cusp. A single lower
power bound holds both there and at all common perturbation positions. -/
theorem common_wire {c t : ℝ} (hc₀ : 0 ≤ c) (hc : c ≤ 1) (ht : t ≤ σ) (ht' : t ≤ 1)
    (hcusp : c * k ≤ dep.Sm.val) (hδ : c ≤ dep.delta.val) :
    let ψ := wire.trans C.port
    a.depth ∘ ψ = ord.common ∘ wire ∧
    (∀ b : Bool, ψ (cond b wireAxes.sigma wireAxes.cusp) = a.ax b) ∧
    ∀ x, c * k ^ t ≤ a.S (ψ x) := by
  intro ψ
  have hk₁ : 1 ≤ k := one_le_two.trans hk
  have hk₀ : 0 ≤ k := zero_le_one.trans hk₁
  have hs := Real.rpow_nonneg hk₀ t
  have htk : k ^ t ≤ k := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk₁ ht'
  refine ⟨funext fun x => C.order (wire x), ?_, ?_⟩
  · intro b
    cases b <;> exact C.moving _
  · intro x
    change c * k ^ t ≤ a.S (C.port (wire x))
    rw [C.depth]
    rcases x with ((_ | _) | x)
    · exact (mul_le_mul_of_nonneg_left htk hc₀).trans hcusp
    · exact (mul_le_of_le_one_left hs hc).trans (Real.rpow_le_rpow_of_exponent_le hk₁ ht)
    · exact mul_le_mul hδ htk hs dep.delta.property.le

include C in
/-- Only the time and error variables are new in the corrected chart.
Their positions can be fixed before the label and marking are known. -/
theorem arc_wire {c t : ℝ} (hc₀ : 0 ≤ c) (hc : c ≤ 1) (ht : t ≤ σ) (ht' : t ≤ 1)
    (hcusp : c * k ≤ dep.Sm.val) (hδ : c ≤ dep.delta.val)
    (htime : c ≤ dep.time.val) (ha : t ≤ dep.a) (herr : c ≤ dep.error.val)
    (ψ : Option Δ ⊕ Bool ⊕ Δ ↪ a.Y)
    (same : ∀ x, ψ (.inr x) = C.port (wire x))
    (orders : ∀ x, a.depth (ψ (.inl x)) = ord.extra x)
    (extra : ∀ x, a.S (ψ (.inl x)) = dep.arc k σ (.inl x)) :
    a.depth ∘ ψ = Sum.elim ord.extra (ord.common ∘ wire) ∧
    (∀ b : Bool, ψ (cond b (wireAxes.right (Option Δ)).sigma
      (wireAxes.right (Option Δ)).cusp) = a.ax b) ∧
    ∀ x, c * k ^ t ≤ a.S (ψ x) := by
  have main := C.common_wire hc₀ hc ht ht' hcusp hδ
  have hk₁ : 1 ≤ k := one_le_two.trans hk
  have hs := Real.rpow_nonneg (zero_le_one.trans hk₁) t
  refine ⟨?_, ?_, ?_⟩
  · funext x
    cases x with
    | inl x => exact orders x
    | inr x => exact (congrArg a.depth (same x)).trans (congrFun main.1 x)
  · intro b
    cases b
    · exact (same (.inl false)).trans (main.2.1 false)
    · exact (same (.inl true)).trans (main.2.1 true)
  · rintro ((_ | x) | x)
    · rw [extra]
      exact mul_le_mul htime (Real.rpow_le_rpow_of_exponent_le hk₁ ha) hs dep.time.property.le
    · rw [extra]
      have htk : k ^ t ≤ k := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk₁ ht'
      exact mul_le_mul herr htk hs dep.error.property.le
    · rw [same]
      exact main.2.2 x

end RoleView
end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
