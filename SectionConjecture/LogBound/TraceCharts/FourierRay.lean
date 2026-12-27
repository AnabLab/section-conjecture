import SectionConjecture.LogBound.TraceCharts.FourierGraph
import SectionConjecture.LogBound.TraceCharts.PriceRay

/-!
# Fourier readings along the ordinary ray

Trmark 309–318 and trmean 217–250. Keep the sigma and cusp arguments
fixed while moving the ordinary roots. All Fourier samples have the
same ordinary displacement and the same price corner.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open MovingGates FullRows Filter Topology Metric InternalSheets Schanuel.Window
open scoped Classical

variable {J Λ X : Type} [Fintype J] [DecidableEq Λ] [Fintype X] [DecidableEq X]
  (d : Axes J) (ψ : J ↪ Λ) {js jc : Λ}
  (hs : ψ d.sigma = js) (hc : ψ d.cusp = jc)
  {n m : ℕ} (ω : Circle) (w : Λ → ℂ) {y : J → ℂ}
  (hy : ∀ j ∈ d.free, y j = w (ψ j))
  (τ : qbar →+* ℂ) (G : Air J qbar X)

include hs hc hy in
/-- Restrict the local comparison on the moving chart to the actual
angular ray. A single parameter works for every Fourier phase. -/
theorem fourier_ray (M : (J → ℂ) → Fin n → Fin m → (Matrix X X ℂ)ˣ)
    (hg : ∀ᶠ z in 𝓝 (0 : J → ℂ), ∀ v : Λ → ℂ, v js = w js → v jc = w jc →
      (∀ j ∈ d.free, z j = v (ψ j)) →
      ∀ a : Fin n, ∀ b : Fin m, let u := FourierPump.read js jc ω v a b ∘ ψ
      ∃ h : AbsoluteGate τ u G, M z a b = evalUnit τ u G h) :
    ∀ᶠ t : ℂ in 𝓝 0, ∀ a : Fin n, ∀ b : Fin m,
      ∃ h : AbsoluteGate τ (ordinaryRay d (FourierPump.read js jc ω w a b ∘ ψ) t) G,
        M (t • y) a b =
          evalUnit τ (ordinaryRay d (FourierPump.read js jc ω w a b ∘ ψ) t) G h := by
  have ht : Tendsto (fun t : ℂ => t • y) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : ℂ => t • y) := by fun_prop
    simpa only [zero_smul] using h.tendsto 0
  filter_upwards [ht.eventually hg] with t h a b
  let v (i) := if i = js ∨ i = jc then w i else t * w i
  have hi (j) (hj : j ∈ d.free) : ψ j ≠ js ∧ ψ j ≠ jc := by
    obtain ⟨h₁, h₂⟩ := (d.mem_free j).mp hj
    exact ⟨fun e => h₂ (ψ.injective (e.trans hs.symm)),
      fun e => h₁ (ψ.injective (e.trans hc.symm))⟩
  have hv (j) (hj : j ∈ d.free) : (t • y) j = v (ψ j) := by
    simp [v, (hi j hj).1, (hi j hj).2, hy j hj]
  have e : ordinaryRay d (FourierPump.read js jc ω w a b ∘ ψ) t =
      FourierPump.read js jc ω v a b ∘ ψ := by
    funext j
    by_cases hj : j ∈ d.free
    · simp [ordinaryRay, hj, v, FourierPump.read, (hi j hj).1, (hi j hj).2]
    · have he : ψ j = js ∨ ψ j = jc := by
        by_contra! h'
        exact hj ((d.mem_free j).mpr ⟨fun he => h'.2 (by rw [he, hc]),
          fun he => h'.1 (by rw [he, hs])⟩)
      simp [ordinaryRay, hj, v, FourierPump.read, he]
  rw [e]
  exact h v (by simp [v]) (by simp [v]) hv a b

omit [Fintype J] in
/-- Fourier phases do not affect the radial comparison with the budget. -/
theorem fourier_ray_norm (e : Λ → ℕ+) (S : Λ → ℝ) (θ : Λ → Circle) (a : Fin n) (b : Fin m)
    (j : J) : ‖(FourierPump.read js jc ω (tint e S θ) a b ∘ ψ) j‖ = rad (e ∘ ψ) (S ∘ ψ) j := by
  simp only [Function.comp_apply, FourierPump.read, norm_mul]
  split_ifs <;> simp [norm_tint, rad]

end SectionConjecture.LogBound.TraceCharts
