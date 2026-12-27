import SectionConjecture.LogBound.PriceChange.HCollect
import SectionConjecture.LogBound.LeafLinks.ScalarPad
import SectionConjecture.LogBound.TraceCharts.SeedBound

/-!
# Component prices of the actual H leaf

Trmean 217–250. Use the full moving allowance before slot inclusion.
The stationary scalar has its two original variables, its own cusp
and the cutback of its own program. Its bound holds at every phase
of the two variables for both the gate and its inverse.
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
open scoped Alphabet Classical

local instance hComponentSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)

variable (n : ℕ) (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)

local notation "design₀" => pairDesign fit F q hc K hz
local notation "X₀" => v.page η n
local notation "Y₀" => scalarPage s n
local notation "time₀" => VolumeComparison.tick i

local notation "bank₀" => hBank v η s n M P d fit F q hc K hz D hw i

variable {A : Type} [Fintype A] (p : A → HRead v) {Y L : Type} [Fintype Y]
    [Field L] [NumberField L] (b : ∀ j, (p j).moving.Chart Y) (χ : A → Bool ↪ Y)
    (φ : L →+* qbar)

local notation "letter₀" => hLetter v η s n M P d hm hm' fit F q hc K hz D hw i p b χ

omit [Fintype A] in
/-- Pumping the entire page does not raise its chart budget. -/
theorem hLetter_moving (j : A)
    (cover : ↑(p j).moving.routeTest ⊆ Set.range φ)
    (inputs : ∀ z, ((p j).moving.r z).InputsOver φ) (l : (design₀).I) :
    Stored φ ((p j).moving.chartBudget η (b j) φ n i) ((letter₀) j l).gM := by
  let g := (p j).moving.chartUnits η (b j) n i hm l.1
  let js := (b j).axis true
  let jc := (b j).axis false
  have h := (p j).moving.chart_stored η (b j) φ n i cover inputs hm l.1
  have he : upU (RingHom.id qbar)
      (FourierPump.pumpU js jc 1 (P * d i) 1 IsPrimitiveRoot.one g) =
      FourierPump.pumpU js jc (φ 1) (P * d i) 1
        (IsPrimitiveRoot.one.map_of_injective φ.injective) (upU (RingHom.id qbar) g) := by
    rw [← FourierPump.pumpU_upU js jc 1 (P * d i) 1 (RingHom.id qbar) IsPrimitiveRoot.one]
    apply Units.ext
    simp only [FourierPump.pumpU_val, map_one]
  change Stored φ _ (upU (RingHom.id qbar)
    (FourierPump.pumpU js jc 1 (P * d i) 1 IsPrimitiveRoot.one g))
  rw [he]
  exact FourierPump.stored_pumpU js jc 1 (P * d i) 1 φ IsPrimitiveRoot.one h

variable (r₀ : ∀ z, CuspPath.Family s.P s.o s.d (band s.ι s.p z))
    (hr : s.mesh = tateMesh r₀) (own : ↑s.o.2.1 ⊆ Set.range s.φ)
    (cover : ↑s.o.2.1 ⊆ Set.range φ)

local notation "cost₀" => s.scalarBudget φ n i (s.P.cutback s.d)

include hr own cover in
omit [Fintype A] in
/-- The idle scalar register costs nothing at the original cutback. -/
theorem hLetter_scalar (j : A) (l : (design₀).I) :
    Stored φ (cost₀) ((letter₀) j l).gS :=
  scalarPad_stored (M i) (s.scalar_stored φ n i r₀ hr own cover hm' l.2)

open TraceCharts InternalSheets RowLaws

include hr own cover in
omit [Fintype A] in
/-- The complete fixed scalar at every compatible coefficient embedding. -/
theorem hLetter_scalar_bound (j : A) (l : (design₀).I) (τ : qbar →+* ℂ)
    (S₀ : Bool → ℝ) (hS : ∀ y, (cost₀).h none (τ.comp φ) y ≤ S₀ y)
    (z : Bool → ℂ) (hz₀ : ∀ y, ‖z y‖ = rad (CompositeHeights.mesh s.P.e) S₀ y) :
    let B₀ := Real.exp ((cost₀).b none (τ.comp φ) +
      depth (CompositeHeights.mesh s.P.e) S₀ (cost₀).m)
    ∃ ha : AbsoluteGate τ z ((letter₀) j l).gS,
      let g := evalUnit τ z ((letter₀) j l).gS ha
      Op g.val B₀ ∧ Op g⁻¹.val B₀ := by
  have hs := hLetter_scalar v η s n M P d hm hm' fit F q hc K hz D hw i p b χ φ
    r₀ hr own cover j l
  exact ⟨absoluteGate_of_stored hs τ hS hz₀, op_evalUnit_of_stored hs τ hS hz₀⟩

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
