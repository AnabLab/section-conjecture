import SectionConjecture.LogBound.PriceChange.HCollect
import SectionConjecture.LogBound.LeafLinks.ScalarPad

/-!
# Two stored components of each collected point

Read off the scalar contribution of the common price at the cutback.
Reuse the same payment to place the whole arithmetic point on either bank.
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

local instance receiverStoreSky : InterpolationSystem := recovery.sky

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
    (φ : L →+* qbar) (u : A → Air Y L (M i × scalarPage s n i))
    {depth : Y → ℕ+} (S : Y → ℝ) (last : GrowthBudget L depth)
    {o : ℕ} (slot : Y ↪ Fin o) (wind : Y → ℕ+) (shift : Y → Circle)
    {N : ℕ} (order : Fin N ≃ A × Fin P)

local notation "budget₀" => cutbackPrice η (fun j => HRead.moving (p j))
  (fun j => HRead.scalar s (p j)) b χ φ n i last

omit [Fintype Y] in
/-- The common arithmetic price pays the stationary page at each mark. -/
theorem scalar_le_cutback (a : A) :
    (s.scalarBudget φ n i (s.P.cutback s.d)).rename (χ a) depth ≤ (budget₀) :=
  (GrowthBudget.right_le_merge _ _).trans (GroupBudget.merge_le (fun j =>
      ((p j).moving.chartBudget η (b j) φ n i).rename (Function.Embedding.refl _) depth) (fun j =>
      (s.scalarBudget φ n i (s.P.cutback s.d)).rename (χ j) depth) last a)

set_option maxHeartbeats 400000 in
/-- This is the unprepared storage hypothesis at the original label. -/
theorem hLetter_stored (a : A)
    (he : depth ∘ Function.Embedding.refl Y = (b a).e)
    (he' : depth ∘ χ a = CompositeHeights.mesh s.P.e)
    (hg : ∀ l, Stored φ ((p a).moving.chartBudget η (b a) φ n i)
      (upU (RingHom.id qbar) ((p a).moving.chartUnits η (b a) n i hm l)))
    (hh : ∀ l, Stored φ (s.scalarBudget φ n i (s.P.cutback s.d))
      (upU s.φ (s.chartUnits n i hm' l))) (l : (design₀).I) :
    Stored φ (budget₀) ((hLetter v η s n M P d hm hm' fit F q hc K hz D hw i p b χ a l).gate
      ((b a).axis true) ((b a).axis false) 1 1 φ IsPrimitiveRoot.one) := by
  have h := jointPump_stored (P * d i) (Equiv.refl ((X₀) i))
    ((Equiv.refl (M i)).prodCongr (Equiv.refl ((Y₀) i)))
    ((b a).axis true) ((b a).axis false)
    (FixedPorts.leg ((X₀).prod (M.prod (Y₀))) P d t (time₀) q i)
    (RingHom.id qbar) s.φ (Function.Embedding.refl _) (χ a)
    ((p a).moving.chartUnits η (b a) n i hm l.1)
    (glTens ((1 : Air Bool s.K (M i)), s.chartUnits n i hm' l.2))
    he he' (hg l.1) (scalarPad_stored (M i) (hh l.2))
  have hgate := jointPoint_gate (P * d i) (Equiv.refl ((X₀) i))
    ((Equiv.refl (M i)).prodCongr (Equiv.refl ((Y₀) i)))
    ((b a).axis true) ((b a).axis false)
    (FixedPorts.leg ((X₀).prod (M.prod (Y₀))) P d t (time₀) q i)
    (RingHom.id qbar) s.φ (Function.Embedding.refl _) (χ a)
    ((p a).moving.chartUnits η (b a) n i hm l.1)
    (glTens ((1 : Air Bool s.K (M i)), s.chartUnits n i hm' l.2)) φ
  rw [← hgate] at h
  exact h.up (GroupBudget.merge_le (fun j =>
      ((p j).moving.chartBudget η (b j) φ n i).rename (Function.Embedding.refl _) depth) (fun j =>
      (s.scalarBudget φ n i (s.P.cutback s.d)).rename (χ j) depth) last a)

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
