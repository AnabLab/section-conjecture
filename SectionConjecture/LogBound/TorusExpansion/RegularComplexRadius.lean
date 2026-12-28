import SectionConjecture.LogBound.TorusExpansion.ConvergentLog
import SectionConjecture.LogBound.InverseChart.UniformChart
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.Roots

/-!
# Complex radius for a primitive of regular differentials

Each regular fraction is an element of a principal étale chart.
The uniform chart estimate bounds its coefficients at all complex
embeddings. Taking one partial derivative detects any nonconstant
coefficient of the primitive with a factor of norm at least one.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusCharts

open InverseChart MvPowerSeries Real OAI.NumberTheory.RankCircuits.EC


variable {k E : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    [CommRing E] [Algebra k E] {h : ℕ}

private theorem conjugate_bound (a : k) : ∃ B : ℝ, ∀ ψ : k →+* ℂ, ‖ψ a‖ ≤ B := by
  obtain ⟨p, hp, he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a
  obtain ⟨B, hB⟩ := ((p.rootSet_finite ℂ).image (fun z => ‖z‖)).bddAbove
  refine ⟨B, fun ψ => hB ⟨ψ a, Polynomial.mem_rootSet.mpr ⟨hp, ?_⟩, rfl⟩⟩
  change Polynomial.aeval (ψ.toRatAlgHom a) p = 0
  rw [Polynomial.aeval_algHom_apply, he, map_zero]

set_option maxHeartbeats 400000 in
private theorem germ_growth (z : Fin h → E) (χ : E →ₐ[k] k)
    (F : E →ₐ[k] MvPowerSeries (Fin h) k)
    (het : (MvPolynomial.eval₂Hom (algebraMap k E) z).Etale)
    (hz : ∀ a, constantCoeff (F a) = χ a)
    (hF : ∀ i, F (z i) = C (χ (z i)) + X i)
    {g : MvPowerSeries (Fin h) k} (hg : g ∈ RegularForms.germs χ F) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (ψ : k →+* ℂ) (d : Fin h →₀ ℕ),
      ‖ψ (coeff d g)‖ ≤ exp (L * (d.degree + 1)) := by
  obtain ⟨r, hr⟩ := hg
  let P := MvPolynomial (Fin h) k
  let m := MvPolynomial.eval₂Hom (algebraMap k E) z
  let := m.toAlgebra
  have : Algebra.Etale P E := RingHom.etale_algebraMap.mp het
  let A := Localization.Away r.den
  let ι := algebraMap E A
  have unit : IsUnit (F r.den) := by
    rw [isUnit_iff_constantCoeff, hz]
    exact isUnit_iff_ne_zero.mpr r.nz
  let f : A →+* MvPowerSeries (Fin h) k :=
    IsLocalization.Away.lift r.den (g := F.toRingHom) unit
  have hf (a : E) : f (ι a) = F a := IsLocalization.Away.lift_eq r.den _ a
  let a : A := IsLocalization.Away.invSelf r.den * ι r.num
  have ha : f a = g := by
    apply unit.mul_left_cancel
    rw [hr, ← hf, ← hf, ← map_mul]
    unfold a ι
    rw [← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
  let v (ψ : k →+* ℂ) := (NormedField.toAbsoluteValue ℂ).comp ψ.injective
  have hc (ψ : k →+* ℂ) (x : k) :
      ∃ b : k, f (algebraMap P A (MvPolynomial.C x)) = C b := by
    refine ⟨x, ?_⟩
    rw [IsScalarTower.algebraMap_apply P E A]
    change f (ι (m (MvPolynomial.C x))) = C x
    rw [hf, show m (MvPolynomial.C x) = algebraMap k E x from
      MvPolynomial.eval₂Hom_C _ _ _, F.commutes, ← c_eq_algebraMap]
  have hx (ψ : k →+* ℂ) (i : Fin h) :
      ∃ b : k, f (algebraMap P A (MvPolynomial.X i)) = C b + X i := by
    refine ⟨χ (z i), ?_⟩
    rw [IsScalarTower.algebraMap_apply P E A]
    change f (ι (m (MvPolynomial.X i))) = _
    rw [hf, show m (MvPolynomial.X i) = z i from MvPolynomial.eval₂Hom_X' _ _ _, hF]
  obtain ⟨D, hD, bound⟩ := uniform_chart (k := k) (R := A) (fun _ : k →+* ℂ => f)
    v (some : Fin h → Option (Fin h)) (fun _ : Unit => a) hc hx
    (fun x => conjugate_bound (constantCoeff (f x)))
  obtain ⟨B, hB⟩ := conjugate_bound (coeff 0 g)
  have pos := hD.trans (le_max_left D B)
  refine ⟨max D B, pos, fun ψ d => ?_⟩
  by_cases hd : d = 0
  · rw [hd, map_zero, Nat.cast_zero, zero_add, mul_one]
    exact (hB ψ).trans ((le_max_right ..).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  have hb : ‖ψ (coeff d (f a))‖ ≤ exp (D * d.degree) := bound ψ () d hd
  rw [ha] at hb
  exact hb.trans (exp_le_exp.mpr (mul_le_mul (le_max_left ..)
    (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _) pos))

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
private theorem primitive_growth (g : MvPowerSeries (Fin h) k)
    (D : Fin h → ℝ)
    (bound : ∀ i (ψ : k →+* ℂ) (d : Fin h →₀ ℕ),
      ‖ψ (coeff d (pderiv i g))‖ ≤ exp (D i * (d.degree + 1))) :
    ∃ L : ℝ, ∀ (ψ : k →+* ℂ) (d : Fin h →₀ ℕ), d ≠ 0 →
      ‖ψ (coeff d g)‖ ≤ exp (L * d.degree) := by
  obtain ⟨L, hL⟩ := Finite.exists_le D
  refine ⟨L, fun ψ d hd => ?_⟩
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hd
  have hi' : 1 ≤ d i := Nat.pos_of_ne_zero hi
  let a := d - Finsupp.single i 1
  have ha : a + Finsupp.single i 1 = d := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi')
  have deg : d.degree = a.degree + 1 := by
    simpa only [map_add, Finsupp.degree_single] using (congrArg Finsupp.degree ha).symm
  have hb := bound i ψ a
  rw [coeff_pderiv, ha, ← Nat.cast_add_one, map_mul, map_natCast, norm_mul,
    Complex.norm_natCast, Nat.cast_add, Nat.cast_one] at hb
  have hc : 1 ≤ (a i : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine ((le_mul_of_one_le_right (norm_nonneg _) hc).trans hb).trans (exp_le_exp.mpr ?_)
  rw [deg, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (hL i) (by positivity)

set_option maxHeartbeats 400000 in
theorem regular_complex_radius : RegularRadius := by
  intro k E _ _ _ _ _ h z χ F het hz hF g hg
  choose D _ bound using fun i => germ_growth z χ F het hz hF (hg i)
  obtain ⟨L, hL⟩ := primitive_growth g D bound
  obtain ⟨B, hB⟩ := conjugate_bound (coeff 0 g)
  refine ⟨exp (-L), max 1 B, exp_pos _, zero_lt_one.trans_le (le_max_left ..), fun ψ d => ?_⟩
  rw [World.monomialValue_const, coeff_map]
  change ‖ψ (coeff d g)‖ * exp (-L) ^ d.degree ≤ max 1 B
  by_cases hd : d = 0
  · rw [hd, map_zero, pow_zero, mul_one]
    exact (hB ψ).trans (le_max_right ..)
  refine (mul_le_mul_of_nonneg_right (hL ψ d hd) (by positivity)).trans ?_
  rw [← exp_nat_mul, ← exp_add, show L * d.degree + d.degree * -L = 0 by ring, exp_zero]
  exact le_max_left ..

end SectionConjecture.LogBound.TorusCharts
