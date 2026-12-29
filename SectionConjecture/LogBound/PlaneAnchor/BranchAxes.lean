import SectionConjecture.LogBound.PlaneAnchor.BranchParameters
import SectionConjecture.LogBound.PlaneAnchor.BranchSeparation
import SectionConjecture.LogBound.PlaneAnchor.NodeAxes

/-!
# Prescribed branch parameters on the normalization

For trperiod, Lemma `lem:gen`, straighten the two germs of an actual node
in its plane chart. The two domains can be different components. The
scalar and one-coordinate descriptions refer to the very same parameter,
for the exterior arcs and the integral waist relation respectively.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open Set Filter Topology
open OAI.NumberTheory.Transcendence Analytic

/-- The axis parameters used for both closed disks and sitting radii. -/
structure BranchParam {D : Type} [TopologicalSpace D] [Plots D] (x : D) where
  map : ℂ → D
  center : map 0 = x
  iso : HolIsoAt map 0
  disk : HolIsoAt (fun z : Cn 1 => map (z 0)) 0

/-- Choose the possible swap once, in the order of the two labelled branches. -/
theorem branch_axes {D T N X E R : Type} [TopologicalSpace D] [Plots D]
    [TopologicalSpace T] [Plots T] [TopologicalSpace N] [T2Space N] [Finite R]
    [TopologicalSpace X] {a : R → E} {b : R → N} {i : E → X} {π : N → X}
    (sq : Excises a b i π) (hp : Continuous π)
    (p : C(D, N)) (q : C(T, N)) (ip : Function.Injective p) (iq : Function.Injective q)
    (x : D) (y : T) (dx : HasDim x 1) (dy : HasDim y 1)
    (ne : p x ≠ q y) (eq : π (p x) = π (q y))
    (f : X → ℂ × ℂ) (zero : f (π (p x)) = 0)
    (hx : HolAt (f ∘ π ∘ p) x) (hy : HolAt (f ∘ π ∘ q) y)
    {V : Set X} (hv : V ∈ 𝓝 (π (p x))) (inj : InjOn f V)
    (van : ∀ u ∈ V, (f u).1 * (f u).2 = 0) :
    ∃ (s : Bool) (u : BranchParam x) (v : BranchParam y), ∀ᶠ z in 𝓝 (0 : ℂ),
      f (π (p (u.map z))) = (bif s then (0, z) else (z, 0)) ∧
      f (π (q (v.map z))) = (bif s then (z, 0) else (0, z)) := by
  obtain ⟨l, l0, il, dl⟩ := branch_parameters x dx
  obtain ⟨r, r0, ir, dr⟩ := branch_parameters y dy
  have cl := p.continuous.continuousAt.comp il.holAt.continuousAt
  have cr := q.continuous.continuousAt.comp ir.holAt.continuousAt
  obtain ⟨L, hL, jl⟩ := il.holImmersionAt.injOn
  obtain ⟨R', hR, jr⟩ := ir.holImmersionAt.injOn
  obtain ⟨U, hU, -, pl, pr, apart⟩ := branch_separation sq cl cr (inter_mem hL hR)
    (fun _ h _ h' e => jl h.1 h'.1 (ip e)) (fun _ h _ h' e => jr h.2 h'.2 (iq e))
    (by simpa only [Function.comp_apply, l0, r0] using ne)
    (by simpa only [Function.comp_apply, l0, r0] using eq)
  have left := (hp.continuousAt.comp cl).preimage_mem_nhds
    (show V ∈ 𝓝 (π ((p ∘ l) 0)) by rwa [Function.comp_apply, l0])
  have right := (hp.continuousAt.comp cr).preimage_mem_nhds
    (show V ∈ 𝓝 (π ((q ∘ r) 0)) by rwa [Function.comp_apply, r0, ← eq])
  have fl : AnalyticAt ℂ (f ∘ π ∘ p ∘ l) 0 :=
    ((show HolAt (f ∘ π ∘ p) (l 0) by rwa [l0]).comp il.holAt).analyticAt
  have fr : AnalyticAt ℂ (f ∘ π ∘ q ∘ r) 0 :=
    ((show HolAt (f ∘ π ∘ q) (r 0) by rwa [r0]).comp ir.holAt).analyticAt
  obtain ⟨s, u, v, u0, v0, hu, hv', du, dv, axes⟩ := Node.node_axes fl fr
    (by simpa only [Function.comp_apply, l0] using zero)
    (by simpa only [Function.comp_apply, r0, ← eq] using zero)
    (inter_mem hU (inter_mem left right))
    (fun _ h _ h' e => pl h.1 h'.1 (inj h.2.1 h'.2.1 e))
    (fun _ h _ h' e => pr h.1 h'.1 (inj h.2.2 h'.2.2 e))
    (fun _ h _ h' e => ((apart _ h.1 _ h'.1).mp (inj h.2.1 h'.2.2 e)).1)
    (Filter.eventually_of_mem left fun _ h => van _ h)
    (Filter.eventually_of_mem right fun _ h => van _ h)
  have iso {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (dg : deriv g 0 ≠ 0) : HolIsoAt g 0 := by
    refine .of_fderiv_bijective (holAt_of_analyticAt hg) ?_
    rw [hg.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]
    refine ⟨fun a b h => ?_, fun b => ⟨b / deriv g 0, ?_⟩⟩
    · simpa [dg] using h
    · simp [div_mul_cancel₀ _ dg]
  exact ⟨s, ⟨l ∘ u, by rw [Function.comp_apply, u0, l0],
    (show HolIsoAt l (u 0) by rwa [u0]).comp (iso hu du), dl u u0 hu du⟩,
    ⟨r ∘ v, by rw [Function.comp_apply, v0, r0],
    (show HolIsoAt r (v 0) by rwa [v0]).comp (iso hv' dv), dr v v0 hv' dv⟩, axes⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
