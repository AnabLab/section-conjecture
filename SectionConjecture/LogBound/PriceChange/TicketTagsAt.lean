import SectionConjecture.LogBound.PriceChange.ForwardTag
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

local instance pairedTicketSky : InterpolationSystem := recovery.sky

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
section
variable
    (a : HRead v) (c : HRead v)
    (qa : a.moving.Chart (Arc Δ)) (qc : c.moving.Chart (Common Δ))
    (t : B × Fin v.N)

local notation "ψ₀" => Function.Embedding.trans (Equiv.toEmbedding (Equiv.sumCongr aa bb)) arcWire
local notation "ψ₁" => bb.toEmbedding.trans wire
local notation "ga" => Moving.chartTags (HRead.moving a) η (Moving.Chart.wire qa) n i t
local notation "gc" => Moving.chartTags (HRead.moving c) η (Moving.Chart.wire qc) n i t
local notation "D₀" => TensorBand.tone k η n i

/-- The two selected tags. The translation can be picked on their full
joint tickets, subject to the same value at the two matched positions. -/
def PresentsTicket (idx : Fin m) : Prop :=
  ∃ (l : wit.Λ) (r jets : ℕ)
    (pr : ∀ o, Fin (r + 1) → (wit.level o l).V)
    (g : ∀ o, (wit.level o l).V → (wit.level o l).M.G)
    (ρ : ∀ o, (wit.level o l).M.G → Equiv.Perm
      (TensorBand.area (SeedEstimates.band ι v.p t) (TensorBand.span n) i))
    (shear : Fin (r + 1) → Equiv.Perm
      (TensorBand.area (SeedEstimates.band ι v.p t) (TensorBand.span n) i)),
    (let u := (wit.ob (wit.lists.forward idx)).1
     let w := (wit.level (wit.pair u.1) l)
     let o := wit.pair u.1
     (ga) = renameGate (ψ₀) (gate HahnSeries.C (ρ o) D₀ (jets * D₀) shear fun j =>
       substMarking w.s (w.arcWalk (pr o) (g o) (u.2 l) j)
         (w.arcWalk_rooted (pr o) (g o) (u.2 l) j))) ∧
   (let u := (wit.oa idx).1
     let w := (wit.level u.1 l)
     (gc) = renameGate (ψ₁) (gate HahnSeries.C (ρ u.1) D₀ (jets * D₀) shear fun j =>
       substMarking w.s' (w.commonWalk (pr u.1) (g u.1) (u.2 l) j)
         (w.commonWalk_rooted (pr u.1) (g u.1) (u.2 l) j))) ∧
    (let u := (wit.ob (wit.lists.forward idx)).1
     let o := wit.pair u.1
     ∀ j f, RunConv (wit.level (wit.pair u.1) l).s wit.R.σ (y ∘ ψ₀)
       ((wit.level (wit.pair u.1) l).arcWalk (pr o) (g o) (u.2 l) j f)) ∧
    (let u := (wit.oa idx).1
     ∀ j f, RunConv (wit.level u.1 l).s' wit.R.σ (z ∘ ψ₁)
       ((wit.level u.1 l).commonWalk (pr u.1) (g u.1) (u.2 l) j f))

end

variable {A C : Type} {P : ℕ}
    (arc : A → HRead v) (common : C → HRead v)
    (qa : ∀ u, (arc u).moving.Chart (Arc Δ))
    (qc : ∀ u, (common u).moving.Chart (Common Δ))
    (oa : Fin m ≃ A × Fin P) (oc : Fin m ≃ C × Fin P)
    (idx : Fin m)

local notation "rowA" => Prod.fst (oa (wit.lists.forward idx))
local notation "rowC" => Prod.fst (oc idx)

set_option maxHeartbeats 400000 in
/-- Simultaneous tag comparison at the two issued positions. The window
and scalar equalities are required even if there are no moving tags. -/
theorem ticket_tags_at_forward {N : ℕ} [NeZero N] {ω : ℂ_[p]} (hω : IsPrimitiveRoot ω N)
    (ha : ∀ t, y (.inl (aa t)) = wit.R.a t) (hb : ∀ j, y (shared j) = z j)
    (ax : ∀ u, (qa u).axis = RoleSlots.moving.trans shared)
    (cx : ∀ u, (qc u).axis = RoleSlots.moving)
    (window : Fin wit.windows → Fin P)
    (hA : ∀ i, (oa i).2 = window (wit.ob i).2)
    (hC : ∀ i, (oc i).2 = window (wit.oa i).2)
    (shots : ∀ t, PresentsTicket v η n i wit aa bb y z
      (arc rowA) (common rowC) (qa rowA) (qc rowC) t idx) :
    (oa (wit.lists.forward idx)).2 = (oc idx).2 ∧
    y ∘ (scalar.trans shared) = z ∘ scalar ∧
    ∀ t, AbsoluteM wit.R.σ y (((arc rowA).moving.chartTags η (qa rowA).wire n i) t).val ∧
      AbsoluteM wit.R.σ z (((common rowC).moving.chartTags η (qc rowC).wire n i) t).val ∧
      ∀ j : Fin N,
        evalM wit.R.σ (FourierPump.phase ((qa rowA).axis true) ((qa rowA).axis false)
          N 1 ω 1 y j 0) (((arc rowA).moving.chartTags η (qa rowA).wire n i) t).val =
        evalM wit.R.σ (FourierPump.phase ((qc rowC).axis true) ((qc rowC).axis false)
          N 1 ω 1 z j 0) (((common rowC).moving.chartTags η (qc rowC).wire n i) t).val := by
  refine ⟨?_, funext (fun j => hb (scalar j)), ?_⟩
  · rw [hA, hC, ← wit.forward_position idx]
  intro t
  obtain ⟨l, r, jets, pr, g, ρ, shear, hta, htc, ha₀, hc₀⟩ := shots t
  let D := TensorBand.tone k η n i
  let G (u : wit.Common) :=
    let w := wit.level u.1 l
    renameGate (bb.toEmbedding.trans RoleSlots.wire)
      (MovingGates.gate HahnSeries.C (ρ u.1) D (jets * D) shear fun j =>
        substMarking w.s' (w.commonWalk (pr u.1) (g u.1) (u.2 l) j)
          (w.commonWalk_rooted (pr u.1) (g u.1) (u.2 l) j))
  have gateC : (common rowC).moving.chartTags η (qc rowC).wire n i t =
      G (wit.oa idx).1 := htc
  let readsC (u : wit.Common) : Prop :=
    ∀ j f, RunConv (wit.level u.1 l).s' wit.R.σ (z ∘ (bb.toEmbedding.trans RoleSlots.wire))
      ((wit.level u.1 l).commonWalk (pr u.1) (g u.1) (u.2 l) j f)
  have convC : readsC (wit.oa idx).1 := hc₀
  rw [← wit.forward_position idx] at gateC convC
  rw [hta, gateC, ax, cx]
  let u := (wit.ob (wit.lists.forward idx)).1
  let o := wit.pair u.1
  exact ((wit.level o l).phase_walk_roles (pr o) (g o) (ρ o) D (jets * D) shear
    (u.2 l) aa bb y z hω ha hb ha₀ convC).2

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
