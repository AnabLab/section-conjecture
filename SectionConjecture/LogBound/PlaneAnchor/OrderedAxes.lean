import SectionConjecture.LogBound.PlaneAnchor.BranchAxes
import SectionConjecture.LogBound.PlaneAnchor.BranchAxis

/-!
# Order every chart of a node by its two normalization points

For trperiod, Lemma `lem:gen`, the lower rim meets the false branch.
Read both axes through the same inverse charts on the central face,
including at all values of the free coefficients.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Set Filter Topology Smoothing
open OAI.NumberTheory.Transcendence Analytic

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {F : Pencil S G}
    {s : S} {c : S → ℂ × ℂ}

/-- Both parametrizations are chosen before quantifying over the free
coefficient vector. The possible exchange of the two axes is simultaneous. -/
theorem Charts.order_branches (A : Charts F s c)
    {D T N X E R : Type} [TopologicalSpace D] [Plots D]
    [TopologicalSpace T] [Plots T] [TopologicalSpace N] [T2Space N] [Finite R]
    [TopologicalSpace X] {a : R → E} {b : R → N} {i : E → X} {π : N → X}
    (sq : Excises a b i π) (hp : Continuous π)
    (p : C(D, N)) (q : C(T, N)) (ip : Function.Injective p) (iq : Function.Injective q)
    (x : D) (y : T) (dx : HasDim x 1) (dy : HasDim y 1)
    (ne : p x ≠ q y) (eq : π (p x) = π (q y))
    (f : X → ℂ × ℂ) (zero : f (π (p x)) = c s) (cont : ContinuousAt f (π (p x)))
    (hx : HolAt (f ∘ π ∘ p) x) (hy : HolAt (f ∘ π ∘ q) y)
    {V : Set X} (hv : V ∈ 𝓝 (π (p x))) (inj : InjOn f V)
    (van : ∀ u ∈ V, F.equation ((s, 0, 0), f u) = 0) :
    ∃ (A' : Charts F s c) (u : BranchParam x) (v : BranchParam y),
      ∀ g : G, ∀ᶠ z in 𝓝 (0 : ℂ),
        f (π (p (u.map z))) = (A'.chart g).xy ((s, g, 0), z, 0) ∧
        f (π (q (v.map z))) = (A'.chart g).xy ((s, g, 0), 0, z) := by
  let C := A.chart 0
  let t : S × G × ℂ := (s, 0, 0)
  let h := fun w => C.uv (t, w)
  have valid : C.At F s c 0 := A.valid 0
  have h0 : h (c s) = 0 := valid.origins.self_of_nhds
  have hol : HolAt h (c s) :=
    holAt_of_analyticAt (valid.forward.comp (f := fun w => (t, w))
      (analyticAt_const.prod analyticAt_id))
  have lim : Tendsto (fun w => (t, f w)) (𝓝 (π (p x))) (𝓝 (t, c s)) :=
    tendsto_const_nhds.prodMk_nhds (zero ▸ cont.tendsto)
  have rad : Tendsto (fun w => (t, h (f w))) (𝓝 (π (p x))) (𝓝 (t, (0 : ℂ × ℂ))) := by
    rw [← h0]
    exact tendsto_const_nhds.prodMk_nhds (valid.forward.continuousAt.tendsto.comp lim)
  let W := {w | C.xy (t, h (f w)) = f w}
  have hw : W ∈ 𝓝 (π (p x)) := lim.eventually valid.left
  have inj' : InjOn (h ∘ f) (V ∩ W) := by
    intro u hu v hv' e
    apply inj hu.1 hv'.1
    exact hu.2.symm.trans ((congrArg (fun z => C.xy (t, z)) e).trans hv'.2)
  have axis : ∀ᶠ w in 𝓝 (π (p x)), (h (f w)).1 * (h (f w)).2 = 0 := by
    filter_upwards [hv, hw, rad.eventually valid.equation] with w h₁ h₂ e
    change F.equation (t, C.xy (t, h (f w))) =
      (h (f w)).1 * (h (f w)).2 - 0 * C.h t at e
    rw [show C.xy (t, h (f w)) = f w from h₂, van w h₁, zero_mul, sub_zero] at e
    exact e.symm
  have pull {Z : Type} [TopologicalSpace Z] [Plots Z] {z : Z} {g : Z → ℂ × ℂ}
      (hg : HolAt g z) (hz : g z = c s) : HolAt (h ∘ g) z :=
    (show HolAt h (g z) by rwa [hz]).comp hg
  obtain ⟨swap, u, v, axes⟩ := branch_axes sq hp p q ip iq x y dx dy ne eq (h ∘ f)
    ((congrArg h zero).trans h0)
    (pull hx zero) (pull hy (by simp only [Function.comp_apply, ← eq, zero]))
    (inter_mem (inter_mem hv hw) axis) (inj'.mono inter_subset_left) (fun _ hw => hw.2)
  let B := bif swap then A.swap else A
  refine ⟨B, u, v, fun g => ?_⟩
  have hx' : Tendsto (fun z => π (p (u.map z))) (𝓝 0) (𝓝 (π (p x))) := by
    simpa only [Function.comp_def, u.center] using
      (hp.continuousAt.comp (p.continuous.continuousAt.comp u.iso.holAt.continuousAt)).tendsto
  have hy' : Tendsto (fun z => π (q (v.map z))) (𝓝 0) (𝓝 (π (p x))) := by
    simpa only [Function.comp_def, v.center, ← eq] using
      (hp.continuousAt.comp (q.continuous.continuousAt.comp v.iso.holAt.continuousAt)).tendsto
  have l : Tendsto (fun z : ℂ => ((s, g), z, (0 : ℂ))) (𝓝 0) (𝓝 ((s, g), 0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have r : Tendsto (fun z : ℂ => ((s, g), (0 : ℂ), z)) (𝓝 0) (𝓝 ((s, g), 0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  filter_upwards [axes, hx'.eventually hw, hy'.eventually hw,
    l.eventually (B.inverse g), r.eventually (B.inverse g)] with z a₁ e₁ e₂ l₁ r₁
  refine ⟨Eq.trans ?_ l₁.symm, Eq.trans ?_ r₁.symm⟩
  · refine e₁.symm.trans ?_
    change C.xy (t, (h ∘ f) (π (p (u.map z)))) = (B.chart 0).xy (t, z, 0)
    rw [a₁.1]
    cases swap <;> rfl
  · refine e₂.symm.trans ?_
    change C.xy (t, (h ∘ f) (π (q (v.map z)))) = (B.chart 0).xy (t, 0, z)
    rw [a₁.2]
    cases swap <;> rfl

end SectionConjecture.LogBound.PlaneAnchor.Node
