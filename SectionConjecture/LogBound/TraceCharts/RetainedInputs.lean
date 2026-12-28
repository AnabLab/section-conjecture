import SectionConjecture.LogBound.TraceCharts.ArcTail
import SectionConjecture.LogBound.LocalSplitting.ActualInputs

/-!
# Simultaneous chart inputs at the measured embedding

Trmark 155–220 and trperiod 982–1013. Keep the two prescribed
root lists and their position maps. The twist applies only to the
coefficients on the arc side.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open MovingGates Radial Ground LocalSplitting Specialize
open Real (exp log)
open scoped Classical

variable {J : Type} [Fintype J]

variable {F V D : Type} [Field F] {φ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule φ v p b)
  [Fintype D] {a : ℕ} {H L : ℝ}
  (w : V → ℕ) (c : ℕ) (P : Chart φ V D a H L) (y : D → Small φ v U.t b)

variable {A X I : Type} [Fintype A] {d : Axes J} (E : IntermediateField ℚ qbar)
  (hE : ∀ x, φ x ∈ E) (eA : A → ℕ+) (e : J → ℕ+) (t : A) (r : X → A)
  (n : ℕ) (slot : X → V) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)

/-- The powered coordinates on the retained axes suffice at every
choice of the two palettes. No distinctness of the slots is needed. -/
theorem retained_inputs (E₁ : IntermediateField ℚ qbar) (hL : 0 ≤ L)
    {A₁ B₁ : Type} (ψA : A ⊕ J ↪ A₁) (ψB : J ↪ B₁)
    (u : A₁ → ℕ+) (v₁ : B₁ → ℕ+) (hu : u ∘ ψA = Sum.elim eA e) (hv : v₁ ∘ ψB = e)
    (S : A₁ → ℝ) (T : B₁ → ℝ) (R : ℝ)
    (ht : arcDepth (archRate p c (U.rate D L)) R ≤ S (ψA (.inl t)))
    (hr : ∀ i, arcDepth (archRate p c (U.rate D L)) R ≤ S (ψA (.inl (r i))))
    (hδ : ∀ i, arcDepth (archRate p c (U.rate D L)) R ≤ S (ψA (.inr (δ i))))
    (hB : ∀ i, R ≤ T (ψB (δ i))) (τ : qbar →+* ℂ) (g : qbar →+* qbar)
    (θ : A₁ → Circle) (θ' : B₁ → Circle) :
    Within (Emb.ofCompleted none τ) (tint u S θ ∘ ψA)
      ((Axes.arc U w c P y E eA e t r n slot δ hE hd).transport g) R ∧
    Within (Emb.ofCompleted none τ) (tint v₁ T θ' ∘ ψB)
      (Axes.common E₁ e δ hd) R := by
  have hA (x : A ⊕ J) {K : ℝ} (hx : K ≤ S (ψA x)) :
      ‖tint u S θ (ψA x)‖ ^ ((Sum.elim eA e x : ℕ+) : ℕ) ≤ exp (-K) := by
    rw [← congrFun hu x]
    exact powered_at_depth (norm_tint u S θ) (ψA x) hx
  refine ⟨Within.at_packet g rfl (arc_within_arch U w c P y E hE eA e t r n slot δ hd hL
    (τ.comp g) R _ (hA _ ht) (fun i => hA _ (hr i)) (fun i => hA _ (hδ i))),
    common_within E₁ e δ hd fun i => ?_⟩
  rw [← congrFun hv (δ i)]
  exact powered_at_depth (norm_tint v₁ T θ') (ψB (δ i)) (hB i)

end SectionConjecture.LogBound.TraceCharts
