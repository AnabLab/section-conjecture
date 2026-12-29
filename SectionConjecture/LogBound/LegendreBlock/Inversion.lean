import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreSystem

/-!
# Inverse coordinates on the two Legendre lines

In the coordinate r = k / w, k = 1/c, the two inverse Legendre coordinates
are affine, fixing k. The common cusp goes to infinity. The two
remaining triples of punctures are disjoint off a finite list in y.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- Reciprocal of the Legendre coordinate with multiplier y. -/
def inverseCoord (k y r : ℂ) := k + (r - k) / y

@[simp] theorem inverseCoord_one (k r : ℂ) : inverseCoord k 1 r = r := by
  simp [inverseCoord]

/-- The three finite excluded points in r. -/
def punctures (k y : ℂ) : Set ℂ :=
  {r | inverseCoord k y r = 0 ∨ inverseCoord k y r ^ 2 = 1}

theorem outside {k y r : ℂ} : r ∉ punctures k y ↔
    inverseCoord k y r ≠ 0 ∧ inverseCoord k y r ^ 2 ≠ 1 :=
  not_or

theorem triple {k y : ℂ} (hy : y ≠ 0) :
    punctures k y = {k - k*y, k + (1-k)*y, k + (-1-k)*y} := by
  ext r
  have value (a) : inverseCoord k y r = a ↔ r = k + (a - k) * y := by
    rw [inverseCoord, add_comm, ← eq_sub_iff_add_eq, div_eq_iff hy, sub_eq_iff_eq_add', add_comm]
  change inverseCoord k y r = 0 ∨ inverseCoord k y r ^ 2 = 1 ↔ _
  rw [sq_eq_one_iff, value, value, value]
  simp [sub_eq_add_neg]

variable (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]

omit [FiniteDimensional ℚ E] in
theorem invertible {k y r : ℂ} (hr : r ∉ punctures k y) :
    (fun _ : Unit => (inverseCoord k y r)⁻¹) ∈ (line E).good := by
  obtain ⟨a, b⟩ := outside.mp hr
  rw [good_iff]
  simpa [inv_pow] using And.intro a b

/-- Identify the complement of each triple with the original
Legendre line, retaining its prescribed coordinate. -/
def inverseChart (k y : ℂ) (hy : y ≠ 0) : ↥(punctures k y)ᶜ ≃ₜ (line E).H.Pt where
  toFun r := (line E).point _ (invertible E r.property)
  invFun x := ⟨k + (((line E).coord x ())⁻¹ - k) * y, by
    have h := (good_iff E _).mp ((line E).good_coord x)
    apply outside.mpr
    simpa [inverseCoord, hy, inv_pow] using h⟩
  left_inv := by
    intro r
    apply Subtype.ext
    dsimp only
    rw [(line E).coord_point]
    simp [inverseCoord, hy]
  right_inv := by
    intro x
    apply (line E).injective_coord
    rw [(line E).coord_point]
    funext i
    cases i
    simp [inverseCoord, hy]
  continuous_toFun := by
    apply (line E).continuous_of_coord
    simp only [(line E).coord_point]
    apply continuous_pi
    intro i
    exact (show Continuous (fun r : ↥(punctures k y)ᶜ => inverseCoord k y r) by
      unfold inverseCoord; fun_prop).inv₀ (fun r => (outside.mp r.property).1)
  continuous_invFun := by
    have c := ((continuous_apply ()).comp (line E).continuous_coord).inv₀
      (fun x => ((good_iff E _).mp ((line E).good_coord x)).1)
    apply Continuous.subtype_mk
    exact continuous_const.add ((c.sub continuous_const).mul continuous_const)

theorem inverseChart_coord (k y : ℂ) (hy : y ≠ 0) (r : ↥(punctures k y)ᶜ) :
    (line E).coord (inverseChart E k y hy r) () = (inverseCoord k y r)⁻¹ :=
  congrFun ((line E).coord_point _ (invertible E r.property)) ()

end
end SectionConjecture.LogBound.LegendreBlock
