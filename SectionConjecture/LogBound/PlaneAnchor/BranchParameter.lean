import SectionConjecture.LogBound.PlaneAnchor.FibreInverse

/-!
# An analytic parameter on a moving branch

Adjoin one unchanged fibre coordinate to the scalar parameter. The
vertical Jacobian of this pair is the original scalar derivative.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
  {f : S × ℂ → ℂ} {p : S}

/-- Invert an analytic parameter on a smooth branch, retaining the full base. -/
theorem branch_parameter (hf : AnalyticAt ℂ f (p, 0)) (h₀ : f (p, 0) = 0)
    (hd : fderiv ℂ f (p, 0) (0, 1) ≠ 0) :
    ∃ v : S × ℂ → ℂ, AnalyticAt ℂ v (p, 0) ∧ v (p, 0) = 0 ∧
      (∀ᶠ t in 𝓝 (p, (0 : ℂ)), v (t.1, f t) = t.2) ∧
      ∀ᶠ t in 𝓝 (p, (0 : ℂ)), f (t.1, v t) = t.2 := by
  let z : S × ℂ × ℂ := (p, 0, 0)
  let u (t : S × ℂ × ℂ) := f (t.1, t.2.1)
  let w (t : S × ℂ × ℂ) := t.2.2
  have hu : AnalyticAt ℂ u z :=
    hf.comp_of_eq (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)) rfl
  have hw : AnalyticAt ℂ w z := analyticAt_snd.comp analyticAt_snd
  have hi : Function.Injective
      (fun a : ℂ × ℂ => fderiv ℂ (fun t => (u t, w t)) z (0, a)) := by
    apply fibre_injective hu hw
    have ds := hasFDerivAt_snd (𝕜 := ℂ) (p := z)
    have dt := (hasFDerivAt_fst (𝕜 := ℂ) (p := z)).prodMk ds.fst
    have du := hf.differentiableAt.hasFDerivAt.comp z dt
    rw [show fderiv ℂ u z = _ from du.fderiv, show fderiv ℂ w z = _ from ds.snd.fderiv]
    change fderiv ℂ f (p, 0) (0, 1) * 1 - fderiv ℂ f (p, 0) (0, 0) * 0 ≠ 0
    simpa using hd
  obtain ⟨g, hg, hl, hr⟩ := fibre_inverse (hu.prod hw) hi
  have hz : (z.1, u z, w z) = z := by simp [z, u, w, h₀]
  rw [hz] at hg hr
  let i (t : S × ℂ) := (t.1, t.2, (0 : ℂ))
  have hi' : AnalyticAt ℂ i (p, 0) := analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  have hg₀ : g (z.1, u z, w z) = z.2 := hl.self_of_nhds
  rw [hz] at hg₀
  refine ⟨fun t => (g (i t)).1, analyticAt_fst.comp (hg.comp_of_eq hi' rfl),
    congrArg Prod.fst hg₀, ?_, ?_⟩
  · filter_upwards [hi'.continuousAt.tendsto.eventually hl] with t ht
    exact congrArg Prod.fst ht
  · filter_upwards [hi'.continuousAt.tendsto.eventually hr] with t ht
    exact congrArg Prod.fst ht

end SectionConjecture.LogBound.PlaneAnchor.Node
