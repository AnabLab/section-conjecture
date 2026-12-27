import SectionConjecture.LogBound.PlaneAnchor.FibreInverse

/-! # Exterior coordinates at regular points of the plane curve -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {F : B × ℂ × ℂ → ℂ} {z : B × ℂ × ℂ}

/-- A regular point of the fixed fibre has a nonzero vertical partial of
the total equation. -/
theorem partial_ne_of_fibre (hf : DifferentiableAt ℂ F z)
    (hn : fderiv ℂ (fun v => F (z.1, v)) z.2 ≠ 0) :
    fderiv ℂ F z (0, 1, 0) ≠ 0 ∨ fderiv ℂ F z (0, 0, 1) ≠ 0 := by
  by_cases hx : fderiv ℂ F z (0, 1, 0) = 0
  · right
    intro hy
    apply hn
    have h := hf.hasFDerivAt.comp (f := fun t : ℂ × ℂ => (z.1, t)) z.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) z.1 z.2)
    apply ContinuousLinearMap.ext
    rintro ⟨a, b⟩
    have he : fderiv ℂ (fun v => F (z.1, v)) z.2 (a, b) = fderiv ℂ F z (0, a, b) :=
      DFunLike.congr_fun h.fderiv (a, b)
    have hv : ((0, a, b) : B × ℂ × ℂ) =
        a • ((0, 1, 0) : B × ℂ × ℂ) + b • ((0, 0, 1) : B × ℂ × ℂ) := by
      simp [Prod.smul_mk]
    change fderiv ℂ (fun v => F (z.1, v)) z.2 (a, b) = 0
    rw [he, hv, map_add, map_smul, map_smul, hx, hy, smul_zero, smul_zero, zero_add]
  · exact .inl hx

/-- Keep the coordinate opposite a nonzero partial. The inverse is on the
ambient plane, allowing the value of the equation to vary as well. -/
theorem affine_inverse [FiniteDimensional ℂ B] (hf : AnalyticAt ℂ F z)
    (hn : fderiv ℂ F z (0, 1, 0) ≠ 0 ∨ fderiv ℂ F z (0, 0, 1) ≠ 0) :
    ∃ G : B × ℂ × ℂ → ℂ,
      ((G = (fun t => t.2.1) ∧ fderiv ℂ F z (0, 0, 1) ≠ 0) ∨
       (G = (fun t => t.2.2) ∧ fderiv ℂ F z (0, 1, 0) ≠ 0)) ∧
      AnalyticAt ℂ G z ∧
      let L := fun t => (G t, F t)
      ∃ q : B × ℂ × ℂ → ℂ × ℂ, AnalyticAt ℂ q (z.1, L z) ∧
        (∀ᶠ t in 𝓝 z, q (t.1, L t) = t.2) ∧
        ∀ᶠ v in 𝓝 (z.1, L z), L (v.1, q v) = v.2 := by
  have ds := hasFDerivAt_snd (𝕜 := ℂ) (p := z)
  rcases hn with hx | hy
  · have hg : AnalyticAt ℂ (fun t => t.2.2) z := analyticAt_snd.comp analyticAt_snd
    refine ⟨fun t => t.2.2, .inr ⟨rfl, hx⟩, hg,
      fibre_inverse (hg.prod hf) (fibre_injective hg hf ?_)⟩
    rw [ds.snd.fderiv]
    change 0 * fderiv ℂ F z (0, 0, 1) - 1 * fderiv ℂ F z (0, 1, 0) ≠ 0
    rw [zero_mul, one_mul, zero_sub]
    exact neg_ne_zero.mpr hx
  · have hg : AnalyticAt ℂ (fun t => t.2.1) z := analyticAt_fst.comp analyticAt_snd
    refine ⟨fun t => t.2.1, .inl ⟨rfl, hy⟩, hg,
      fibre_inverse (hg.prod hf) (fibre_injective hg hf ?_)⟩
    rw [ds.fst.fderiv]
    change 1 * fderiv ℂ F z (0, 0, 1) - 0 * fderiv ℂ F z (0, 1, 0) ≠ 0
    rwa [one_mul, zero_mul, sub_zero]

end SectionConjecture.LogBound.PlaneAnchor.Node
