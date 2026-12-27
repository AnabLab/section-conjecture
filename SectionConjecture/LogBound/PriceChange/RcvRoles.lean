import SectionConjecture.LogBound.LocalSplitting.RcvPhase
import SectionConjecture.LogBound.PriceChange.RoleSlots

/-!
# Actual shared slots for a phase comparison

The smaller moving substitutions omit the two ramp entries and scalar variables.
The receiver uses the common list at every shared slot in the two full tuples.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.LocalSplitting.LevelWitness

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux MarkedCharts
open MovingGates Specialize FullRows FourierGates PriceChange.RoleSlots
open PadicSchanuel.LocalWeights

variable {p : ℕ} [Fact p.Prime] {R : RootData p} (w : LevelWitness R)
    {l : ℕ} (pr : Fin (l + 1) → w.V) (g : w.V → w.M.G)
    {L : Type} [Fintype L] [DecidableEq L] (ρ : w.M.G → Equiv.Perm L)
    (D m : ℕ) (shear : Fin (l + 1) → Equiv.Perm L) (x : ∀ v, w.La v)
    {Δ : Type} [Fintype Δ] [DecidableEq Δ] (aa : R.A ≃ Option Δ) (bb : R.B ≃ Bool ⊕ Δ)
    (y : Arc Δ → ℂ_[p]) (z : Common Δ → ℂ_[p])

local notation "ψ₀" => Function.Embedding.trans (Equiv.toEmbedding (Equiv.sumCongr aa bb)) arcWire
local notation "ψ₁" => bb.toEmbedding.trans wire

/-- Moving phases and the stationary scalar tuple for one matched shot. -/
theorem phase_walk_roles {N : ℕ} [NeZero N] {ω : ℂ_[p]} (hω : IsPrimitiveRoot ω N)
    (ha : ∀ t, y (.inl (aa t)) = R.a t)
    (hb : ∀ j, y (shared j) = z j)
    (ha₀ : ∀ i f, RunConv w.s R.σ (y ∘ (ψ₀)) (w.arcWalk pr g x i f))
    (hc₀ : ∀ i f, RunConv w.s' R.σ (z ∘ (ψ₁)) (w.commonWalk pr g (w.matching x) i f)) :
    let Ga := renameGate (ψ₀) (gate HahnSeries.C ρ D m shear fun i =>
      substMarking w.s (w.arcWalk pr g x i) (w.arcWalk_rooted pr g x i))
    let Gc := renameGate (ψ₁) (gate HahnSeries.C ρ D m shear fun i =>
      substMarking w.s' (w.commonWalk pr g (w.matching x) i)
        (w.commonWalk_rooted pr g (w.matching x) i))
    y ∘ (scalar.trans shared) = z ∘ scalar ∧
      AbsoluteM R.σ y Ga.val ∧ AbsoluteM R.σ z Gc.val ∧
      ∀ j : Fin N,
        evalM R.σ (FourierPump.phase (shared (moving true)) (shared (moving false))
          N 1 ω 1 y j 0) Ga.val =
        evalM R.σ (FourierPump.phase (moving true) (moving false) N 1 ω 1 z j 0) Gc.val :=
  ⟨funext (fun i => hb (scalar i)),
    w.phase_walk_tag pr g ρ D m shear x (shared (moving true)) (shared (moving false))
      (moving true) (moving false) (ψ₀) (ψ₁) y z hω ha (fun j => hb (wire (bb j)))
      (fun _ => Sum.inl_ne_inr) (fun _ => Sum.inl_ne_inr)
      (fun _ => (shared (Δ := Δ)).injective.eq_iff) (fun _ => (shared (Δ := Δ)).injective.eq_iff) ha₀ hc₀⟩

end SectionConjecture.LogBound.LocalSplitting.LevelWitness
