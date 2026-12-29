import SectionConjecture.LogBound.LeafGates.RcvCollect
import SectionConjecture.LogBound.PriceChange.HLayout
import SectionConjecture.LogBound.LocalSplitting.StoredMatch

/-!
# Sampling the collected menus at the two receiver tuples

The moving preparation is fixed in HRead. The scalar program and the
realized gate at each of its slots are fixed as well.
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

local instance receiverPagesSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue

open PadicSchanuel.LocalWeights

variable {p : ℕ} [Fact p.Prime] {B : Type} [Fintype B] {ι : B → Type}
    [∀ t, Finite (ι t)] {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ)
    (s : Program k η' J α) (n i : ℕ)
    {Y Y' : Type} [Fintype Y] [Fintype Y'] [DecidableEq Y] [DecidableEq Y']
    (a c : HRead v) (qa : a.moving.Chart Y) (qc : c.moving.Chart Y')
    (σ : qbar →+* ℂ_[p]) (y : Y → ℂ_[p]) (z : Y' → ℂ_[p])

local notation "ta" => a.moving.chartTags η qa.wire n i
local notation "tc" => c.moving.chartTags η qc.wire n i

set_option maxHeartbeats 400000 in
/-- Compare the moving pages at every rotation of the same sampled belt. -/
theorem chartUnits_at_receiver {m : Menu} (hm : v.prep.meal.menu = m)
    {N : ℕ} [NeZero N] {ω : ℂ_[p]} (hω : IsPrimitiveRoot ω N)
    (tags : ∀ t, AbsoluteM σ y ((ta) t).val ∧ AbsoluteM σ z ((tc) t).val ∧
      ∀ j : Fin N,
        evalM σ (FourierPump.phase (qa.axis true) (qa.axis false) N 1 ω 1 y j 0) ((ta) t).val =
        evalM σ (FourierPump.phase (qc.axis true) (qc.axis false) N 1 ω 1 z j 0) ((tc) t).val)
    (l : Slot (layout m)) :
    let g := a.moving.chartUnits η qa n i hm l
    let g' := c.moving.chartUnits η qc n i hm l
    AbsoluteM σ y g.val ∧ AbsoluteM σ z g'.val ∧
      ∀ j : Fin N,
        evalM σ (FourierPump.phase (qa.axis true) (qa.axis false) N 1 ω 1 y j 0) g.val =
        evalM σ (FourierPump.phase (qc.axis true) (qc.axis false) N 1 ω 1 z j 0) g'.val := by
  intro g g'
  let x := atSlot v.prep.meal (LeafTemplates.same v.prep.meal hm) l
  have hw := FourierPump.norm_eq_one_of_pow_eq_one (NeZero.ne N) hω.pow_eq_one
  have ha : qa.axis true ≠ qa.axis false := qa.axis.injective.ne (by decide)
  have hc : qc.axis true ≠ qc.axis false := qc.axis.injective.ne (by decide)
  have hit (j : Fin N) := evalM_collect_of_tags (counter k (melodies k η) n) i σ σ
    (FourierPump.phase (qa.axis true) (qa.axis false) N 1 ω 1 y j 0)
    (FourierPump.phase (qc.axis true) (qc.axis false) N 1 ω 1 z j 0) (ta) (tc) x
    (fun t a b => FourierPump.absolute_phase _ _ N 1 ha hw (norm_one : ‖(1 : ℂ_[p])‖ = 1)
      j 0 ((tags t).1 a b))
    (fun t a b => FourierPump.absolute_phase _ _ N 1 hc hw (norm_one : ‖(1 : ℂ_[p])‖ = 1)
      j 0 ((tags t).2.1 a b))
    (fun t => (tags t).2.2 j)
  have ha₀ : FourierPump.phase (qa.axis true) (qa.axis false) N 1 ω 1 y 0 0 = y := by
    funext j
    simp [FourierPump.phase]
  have hc₀ : FourierPump.phase (qc.axis true) (qc.axis false) N 1 ω 1 z 0 0 = z := by
    funext j
    simp [FourierPump.phase]
  have hh := hit 0
  rw [ha₀, hc₀] at hh
  exact ⟨hh.1, hh.2.1, fun j => (hit j).2.2⟩

omit [DecidableEq Y'] in
/-- The stationary page is paid by the common arithmetic price.
Use Program.scalar_stored at the original cutback and the right
component of GroupBudget.merge_le. This handles both Bool slots. -/
theorem scalar_at_receiver {m' : Menu} (hm' : s.prep.meal.menu = m')
    {F : Type} [Field F] [NumberField F] (φ : F →+* qbar) (χ : Bool ↪ Y')
    {e : Y' → ℕ+} (he : e ∘ χ = CompositeHeights.mesh s.P.e)
    {price : GrowthBudget F e}
    (store : ∀ l, Stored φ (s.scalarBudget φ n i (s.P.cutback s.d))
      (upU s.φ (s.chartUnits n i hm' l)))
    (hb : (s.scalarBudget φ n i (s.P.cutback s.d)).rename χ e ≤ price)
    {r : Y' → ℝ} (hz : ∀ j, ‖z j‖ = rad e r j)
    (hs : ∀ j, price.h (some (primeAt p)) (σ.comp φ) j < r j)
    (l : Slot (layout m')) :
    AbsoluteM (σ.comp s.φ) (z ∘ χ) (s.chartUnits n i hm' l).val := by
  have ht := ((store l).rename χ he).up hb
  obtain ⟨ha, hi⟩ := absoluteM_of_carries (σ.comp φ) z ht.carries
    (σ.comp φ) (fun _ => rfl) (inside_of_eq_rad hz) hs
  have hv := (LocalSplitting.absolute_of_point ht σ z ha hi).1
  rw [renameGate_val, absoluteM_rename, upU_val, absoluteM_up] at hv
  exact hv

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
