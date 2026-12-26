import SectionConjecture.LogBound.PlaneAnchor.ChartArc

/-!
# The vertical derivative in a linear disc coordinate
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open Filter Topology

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Vertical determinant of the linear coordinate and the plane equation. -/
def det (k : ℂ × ℂ →L[ℂ] ℂ) (F : B × ℂ × ℂ → ℂ) (x : B × ℂ × ℂ) : ℂ :=
  k (1, 0) * fderiv ℂ F x (0, 0, 1) - k (0, 1) * fderiv ℂ F x (0, 1, 0)

variable {F : B × ℂ × ℂ → ℂ}

/-- The vertical determinant varies holomorphically with all parameters. -/
theorem analyticAt_det (k : ℂ × ℂ →L[ℂ] ℂ) {x : B × ℂ × ℂ}
    (hf : AnalyticAt ℂ F x) : AnalyticAt ℂ (det k F) x := by
  have ha (v : B × ℂ × ℂ) : AnalyticAt ℂ (fun r => fderiv ℂ F r v) x :=
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv
  exact (analyticAt_const.mul (ha (0, 0, 1))).sub (analyticAt_const.mul (ha (0, 1, 0)))

private theorem cramer {a b c d x y : ℂ} (hk : x * a + y * b = 1)
    (hf : x * c + y * d = 0) (hn : a * d - b * c ≠ 0) :
    x = d * (a * d - b * c)⁻¹ ∧ y = -c * (a * d - b * c)⁻¹ := by
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, eq_div_iff hn, eq_div_iff hn]
  constructor
  · linear_combination d * hk - b * hf
  · linear_combination a * hf - c * hk

/-- For a regular linear coordinate, the two derivatives of the disc are the
rotated gradient of the equation divided by the same vertical determinant. -/
theorem disc_tangent {k : ℂ × ℂ →L[ℂ] ℂ} {z : B × ℂ} {b : B × ℂ → ℂ × ℂ}
    (hb : DifferentiableAt ℂ b z) (hf : DifferentiableAt ℂ F (z.1, b z))
    (he : ∀ᶠ t in 𝓝 z, k (b t) = t.2 ∧ F (t.1, b t) = 0)
    (hn : det k F (z.1, b z) ≠ 0) :
    fderiv ℂ (fun t => (b t).1) z (0, 1) =
      fderiv ℂ F (z.1, b z) (0, 0, 1) * (det k F (z.1, b z))⁻¹ ∧
    fderiv ℂ (fun t => (b t).2) z (0, 1) =
      -fderiv ℂ F (z.1, b z) (0, 1, 0) * (det k F (z.1, b z))⁻¹ := by
  let v := fderiv ℂ b z (0, 1)
  have d := (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have e := d.continuousAt.tendsto.eventually he
  have db : HasDerivAt (fun u => b (z.1, u)) v z.2 :=
    hb.hasFDerivAt.comp_hasDerivAt z.2 d
  have ek : k v = 1 := (k.hasFDerivAt.comp_hasDerivAt z.2 db).unique
    ((hasDerivAt_id z.2).congr_of_eventuallyEq (e.mono fun _ h => h.1))
  have ef : fderiv ℂ F (z.1, b z) (0, v) = 0 :=
    (hf.hasFDerivAt.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk db)).unique
      ((hasDerivAt_const z.2 (0 : ℂ)).congr_of_eventuallyEq (e.mono fun _ h => h.2))
  have vk : v = v.1 • ((1, 0) : ℂ × ℂ) + v.2 • ((0, 1) : ℂ × ℂ) := by
    simp [Prod.smul_mk]
  have vf : ((0, v) : B × ℂ × ℂ) =
      v.1 • ((0, 1, 0) : B × ℂ × ℂ) + v.2 • ((0, 0, 1) : B × ℂ × ℂ) := by
    simp [Prod.smul_mk]
  rw [vk, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at ek
  rw [vf, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at ef
  rw [hb.hasFDerivAt.fst.fderiv, hb.hasFDerivAt.snd.fderiv]
  exact cramer ek ef hn

end SectionConjecture.LogBound.PlaneAnchor.Arc
