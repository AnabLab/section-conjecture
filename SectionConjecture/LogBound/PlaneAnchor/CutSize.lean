import SectionConjecture.LogBound.PlaneAnchor.LargeWindows
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compact parameter neighbourhood after choosing cuts

Once both cuts at each edge are fixed and nonzero, the product of the
two cut radii strictly dominates the smoothing parameter at every edge
throughout one compact neighbourhood of the central parameter.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open Filter Topology Set

variable {S G E : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {A : E → Chart S G} {p : S} {g : G}
    {U : Set (S × G × ℂ)} {r : ℝ} {u v : E → ℂ}

/-- The compact neighbourhood may depend on the cuts, but works at every edge. -/
theorem LargeWindows.cut_size [Finite E] [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]
    (H : LargeWindows A F U r) (hU : U ∈ 𝓝 (p, g, (0 : ℂ)))
    (hu : ∀ e, u e ≠ 0) (hv : ∀ e, v e ≠ 0) :
    ∃ K ∈ 𝓝 (p, g, (0 : ℂ)), IsCompact K ∧ K ⊆ U ∧
      ∀ e y, y ∈ K → ‖y.2.2 * (A e).h y‖ < ‖u e‖ * ‖v e‖ := by
  have small (e : E) : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ‖y.2.2 * (A e).h y‖ < ‖u e‖ * ‖v e‖ := by
    have hc : ContinuousAt (fun y : S × G × ℂ => y.2.2 * (A e).h y) (p, g, 0) :=
      continuousAt_snd.snd.mul (H.analytic e _ (mem_of_mem_nhds hU)).continuousAt
    have hp := mul_pos (norm_pos_iff.mpr (hu e)) (norm_pos_iff.mpr (hv e))
    exact hc.norm.eventually (gt_mem_nhds (show
      ‖(0 : ℂ) * (A e).h (p, g, 0)‖ < ‖u e‖ * ‖v e‖ by simpa using hp))
  let : ProperSpace S := FiniteDimensional.proper ℂ S
  let : ProperSpace G := FiniteDimensional.proper ℂ G
  have inside : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), y ∈ U := hU
  obtain ⟨K, hK, sub, hc⟩ := local_compact_nhds (inside.and (eventually_all.mpr small))
  exact ⟨K, hK, hc, fun _ hy => (sub hy).1, fun e _ hy => (sub hy).2 e⟩

/-- Shrinking both cuts separately at each edge preserves disjointness
on every fibre of the original parameter domain. -/
theorem LargeWindows.cut_apart (H : LargeWindows A F U r)
    (hu : ∀ e, ‖u e‖ < r) (hv : ∀ e, ‖v e‖ < r)
    {y : S × G × ℂ} (hy : y ∈ U) (i k : E) (hik : i ≠ k) :
    Disjoint ((A i).patch F y (u i) (v i)) ((A k).patch F y (u k) (v k)) := by
  have hr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg H.pos.le]
  have sub (e : E) : (A e).patch F y (u e) (v e) ⊆ (A e).patch F y (r : ℂ) (r : ℂ) := by
    rintro x ⟨he, hx, h₁, h₂⟩
    refine ⟨he, hx, ?_, ?_⟩
    · rw [hr]
      exact h₁.trans (hu e).le
    · rw [hr]
      exact h₂.trans (hv e).le
  exact (H.apart y hy i k hik).mono (sub i) (sub k)

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
