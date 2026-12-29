import SectionConjecture.LogBound.TraceCharts.LeafCover
import SectionConjecture.LogBound.TraceCharts.WindowBounds

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.GraphData

open Trace InternalSheets FullRows Pivot
open OAI.NumberTheory.Transcendence Schanuel.ThermalPrice
open scoped Classical

/-- Bound one window at one joint marking. Each point atom has its own
moving, seed and spectator spaces, with common sample counts N and d. -/
theorem bounds_leafValues {g n : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)}
    (G : GraphData g Λ S n) {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X}
    {I J L : Type} {A D : Branch (Atom I J)} {θ : ℝ} {N d : ℕ}
    (leaf : Fin G.w → I → PointLeaf N d L B.Leg)
    (GM : (G.D →+* ℂ) → ∀ i c, Fin N → Fin d →
      (Matrix (leaf i c).XM (leaf i c).XM ℂ)ˣ)
    (GS : ∀ i c, Fin N → Fin d → (Matrix (leaf i c).XS (leaf i c).XS ℂ)ˣ)
    (perm : Fin G.w → J → Equiv.Perm B.Leg) (r : X ≃ B.Leg)
    (present future : Fin G.w → Set B.Leg) (C₁ C₂ : Fin G.w → ℝ) (q : ℝ)
    (δ : G.D →+* ℂ) (i : Fin G.w) {a b ω σ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 ≤ a * b)
    (hM : ∀ c l k, Op (GM δ i c l k).val a ∧ Op (GM δ i c l k)⁻¹.val a)
    (hS : ∀ c l k, Op (GS i c l k).val b ∧ Op (GS i c l k)⁻¹.val b)
    (hw : Op B.W.gen.mat ω)
    (hl : ∀ l, |(Stack.Window.labels A D l).2 / θ| ≤ σ)
    (h₁ : |C₁ i / θ| ≤ σ) (h₂ : |(C₂ i - q) / θ| ≤ σ) :
    Bounds (G.leafValues (B := B) (θ := θ) (A := A) (D := D)
      leaf GM GS perm r present future C₁ C₂ q δ i) (a * b) ω σ := by
  have h c := op_leafUnit_sampled (leaf i c).eM (leaf i c).τ ha hb (hM c) (hS c)
  exact bounds_complexWindow _ (perm i) r (present i) (future i) (C₁ i) (C₂ i) q hab
    (fun c => (h c).1) (fun c => (h c).2) hw hl h₁ h₂

end SectionConjecture.LogBound.TraceCharts.GraphData
