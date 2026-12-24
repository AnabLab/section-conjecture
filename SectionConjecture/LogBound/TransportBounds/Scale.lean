import SectionConjecture.LogBound.IntegralFrames.Operator

/-!
# Scaling a marked germ at an arbitrary nonzero centre

Section 23, the radius loss at a Taylor centre. Use
multiplicative coordinates on the marked sheets before
returning to the additive Taylor parameter.
-/

namespace SectionConjecture.LogBound.TransportBounds

noncomputable section
open OAI.NumberTheory.Transcendence PadicSchanuel
open Polylogarithm FourierFrames PolyAction HeightBounds.RadicalBounds
open PowerSeries IntegralGerms

variable {N : ℕ} [NeZero N] {s : Shape} {c : s.Code} {i : s.Q}
    {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v) (hN : v N = 1)
    {ζ : ℂ} {a : EndpointRoots s c i N} (ha : a.Settled v ζ)

/-- Rescaling the variable does not change a constant germ. -/
theorem fixed (x z : ℂ) : rescale x (C z) = C z := by
  ext n
  rw [coeff_rescale, coeff_C]
  split
  · subst n
    simp
  · simp

/-- Rescaling preserves the specified sheet at zero. -/
theorem zero (x : ℂ) (f : ℂ⟦X⟧) :
    constantCoeff (rescale x f) = constantCoeff f := by
  simp only [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul]

/-- Carry all choices of roots and their branch conditions
through rescaling by the same factor. -/
def scaled {z : ℂ} {t : ℂ⟦X⟧} (w : Sheets v N ζ z t) (x : ℂ) :
    Sheets v N ζ z (rescale x t) where
  w b := Units.map (rescale x).toMonoidHom (w.w b)
  power b := by
    change rescale x (w.w b).val ^ N = _
    rw [← map_pow, w.power, map_add, map_one, map_mul, fixed]
  marked b := by
    change Radicals.Branch N v _ (constantCoeff (rescale x (w.w b).val))
    rw [zero]
    exact w.marked b

include ha in
/-- Pull the endpoint binomial back to the unit disk. -/
theorem relative (d : ℤ) :
    rescale (a.r i ^ N) (rho a d) = PowerSeries.binomialSeries ℂ ((d : ℚ) / N) := by
  rw [rho, rescale_rescale, inv_mul_cancel₀ (pow_ne_zero _ (ha.good.r_ne i)), rescale_one]
  rfl

include ha hN in
/-- Every signed power of every sheet is integral in the
relative parameter, without a unit assumption on the centre. -/
theorem sheets (hζ : IsPrimitiveRoot ζ N) (e : s.Sheet c i (ZMod N)) :
    Controlled hv (Units.map (rescale (a.r i ^ N)).toMonoidHom ((a.expand ζ).w e)) := by
  have h := Radicals.abs_primitive hζ v
  have hm := (ha.branch e).small
  rw [rise, v.map_neg, map_mul, map_pow, h, one_pow, one_mul] at hm
  exact IntegralGerms.sheet hv hN h hm (by rw [zero, rho_cc])
    (by rw [relative ha]; exact binomial hv hN _)
    (scaled (IntegralFrames.sheets ha e.1) (a.r i ^ N)) e.2

end
end SectionConjecture.LogBound.TransportBounds
