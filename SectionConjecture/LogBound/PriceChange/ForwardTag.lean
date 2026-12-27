import SectionConjecture.LogBound.PriceChange.RcvRoles
import SectionConjecture.LogBound.PriceChange.HLayout
import SectionConjecture.LogBound.TorusLevels.MatchedGates

/-!
# The shot at the physical forward position

Use the full lists of the successful lift. Its window and all rotations
of the inner sample are shared by the two corresponding shots.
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

local instance receiverShotSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue

open PadicSchanuel.LocalWeights
open LocalSplitting PriceChange.RoleSlots MovingGates

variable {p : ℕ} [Fact p.Prime] {B : Type} [Fintype B] {ι : B → Type}
    [∀ t, Finite (ι t)] {k J α : ℝ} (v : Moving ι k J α) (η : ℝ) (n i : ℕ)
    {m : ℕ} (wit : SuccessWitness p m) {Δ : Type} [Fintype Δ] [DecidableEq Δ]
    (aa : wit.R.A ≃ Option Δ) (bb : wit.R.B ≃ Bool ⊕ Δ)
    (y : Arc Δ → ℂ_[p]) (z : Common Δ → ℂ_[p])
    (a : wit.Arc → HRead v) (c : wit.Common → HRead v)
    (qa : ∀ u, (a u).moving.Chart (Arc Δ)) (qc : ∀ u, (c u).moving.Chart (Common Δ))
    (t : B × Fin v.N) (l : wit.Λ)

local notation "ψ₀" => Function.Embedding.trans (Equiv.toEmbedding (Equiv.sumCongr aa bb)) arcWire
local notation "ψ₁" => bb.toEmbedding.trans wire
local notation "ga" u => Moving.chartTags (HRead.moving (a u)) η (Moving.Chart.wire (qa u)) n i t
local notation "gc" u => Moving.chartTags (HRead.moving (c u)) η (Moving.Chart.wire (qc u)) n i t
local notation "D₀" => TensorBand.tone k η n i

variable (r jets : ℕ) (pr : ∀ o, Fin (r + 1) → (wit.level o l).V)
    (g : ∀ o, (wit.level o l).V → (wit.level o l).M.G)
    (ρ : ∀ o, (wit.level o l).M.G → Equiv.Perm
      (TensorBand.area (SeedEstimates.band ι v.p t) (TensorBand.span n) i))
    (shear : Fin (r + 1) → Equiv.Perm
      (TensorBand.area (SeedEstimates.band ι v.p t) (TensorBand.span n) i))

local notation "wa" u => wit.level (wit.pair (Sigma.fst u)) l
local notation "wc" u => wit.level (Sigma.fst u) l

set_option maxHeartbeats 400000 in
/-- The window, scalar tuple and single-tag hypothesis of the
whole-menu comparison at the physical forward index. -/
theorem shot_at_forward {N : ℕ} [NeZero N] {ω : ℂ_[p]} (hω : IsPrimitiveRoot ω N)
    (ha : ∀ t, y (.inl (aa t)) = wit.R.a t) (hb : ∀ j, y (shared j) = z j)
    (ax : ∀ u, (qa u).axis = RoleSlots.moving.trans shared) (cx : ∀ u, (qc u).axis = RoleSlots.moving)
    (hta : ∀ u : wit.Arc,
      let w := wa u
      let o := wit.pair u.1
      (ga u) = renameGate (ψ₀) (gate HahnSeries.C (ρ o) D₀ (jets * D₀) shear fun j =>
        substMarking w.s (w.arcWalk (pr o) (g o) (u.2 l) j)
          (w.arcWalk_rooted (pr o) (g o) (u.2 l) j)))
    (htc : ∀ u : wit.Common,
      let w := wc u
      (gc u) = renameGate (ψ₁) (gate HahnSeries.C (ρ u.1) D₀ (jets * D₀) shear fun j =>
        substMarking w.s' (w.commonWalk (pr u.1) (g u.1) (u.2 l) j)
          (w.commonWalk_rooted (pr u.1) (g u.1) (u.2 l) j)))
    (idx : Fin m)
    (ha₀ : let u := (wit.ob (wit.lists.forward idx)).1
           let o := wit.pair u.1
           ∀ j f, RunConv (wa u).s wit.R.σ (y ∘ ψ₀)
             ((wa u).arcWalk (pr o) (g o) (u.2 l) j f))
    (hc₀ : let u := (wit.oa idx).1
           ∀ j f, RunConv (wc u).s' wit.R.σ (z ∘ ψ₁)
             ((wc u).commonWalk (pr u.1) (g u.1) (u.2 l) j f)) :
    let u := wit.ob (wit.lists.forward idx)
    let u' := wit.oa idx
    u.2 = u'.2 ∧ y ∘ (scalar.trans shared) = z ∘ scalar ∧
      AbsoluteM wit.R.σ y (ga (Prod.fst u)).val ∧ AbsoluteM wit.R.σ z (gc (Prod.fst u')).val ∧
      ∀ j : Fin N,
        evalM wit.R.σ (FourierPump.phase ((qa u.1).axis true) ((qa u.1).axis false)
          N 1 ω 1 y j 0) (ga (Prod.fst u)).val =
        evalM wit.R.σ (FourierPump.phase ((qc u'.1).axis true) ((qc u'.1).axis false)
          N 1 ω 1 z j 0) (gc (Prod.fst u')).val := by
  rw [← wit.forward_position idx] at hc₀ ⊢
  intro u u'
  refine ⟨rfl, ?_⟩
  rw [hta u.1, htc u'.1, ax, cx]
  let o := wit.pair u.1.1
  exact (wit.level o l).phase_walk_roles (pr o) (g o) (ρ o) D₀ (jets * D₀) shear
    (u.1.2 l) aa bb y z hω ha hb ha₀ hc₀

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
