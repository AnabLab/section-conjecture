import SectionConjecture.LogBound.PeriodFlags.RelativeRowTaylor
import SectionConjecture.LogBound.PeriodFlags.JetKummerFlag
import SectionConjecture.LogBound.PeriodFlags.JetBlocks

/-!
# The value of the horizontal polynomial column at the mark

The first letter is minus one. Thus the degree-one period block acts by
the transpose of its lower-right block and subtracts the boundary row.
The inverse substitution restores that row before applying the inverse
transpose. The constant tensor factor keeps the torus copies separate.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open Matrix MvPolynomial ProductRelations JointPlan.Centres

variable {H : Hall} {h d R : ℕ} {A B : Panel 2 H (Unit ⊕ Fin h)}
    {V : Panel 2 H (Request h d)} {W : Panel 2 H (Request h (R - 1))}

/-- Invert the period action at every degree by inverting the substitution
on the individual variables. -/
theorem PolynomialPower.inverse_period_polynomial (pow : PolynomialPower A d V)
    (v : H.Mark) (φ ψ : Fin h → MvPolynomial (Fin h) ℂ)
    (letters : ∀ i, expandColumns (A.P v).val (letter ℂ h) i = aeval φ (letter ℂ h i))
    (back : ∀ j, aeval ψ (φ j) = X j) (x : Request h d → ℂ) :
    aeval ψ (polynomial x) = polynomial ((V.P v)⁻¹.val *ᵥ x) := by
  have eq : polynomial x = aeval φ (polynomial ((V.P v)⁻¹.val *ᵥ x)) := by
    rw [← pow.period_polynomial v φ letters, gl_mulVec_inv_cancel]
  rw [eq, comp_aeval_apply, funext back, aeval_X_left_apply]

private def originHom (h : ℕ) : MvPowerSeries (Fin h) ℂ →ₐ[ℂ] ℂ where
  toRingHom := MvPowerSeries.constantCoeff
  commutes' c := MvPowerSeries.constantCoeff_C c

private def originMap (h : ℕ) :
    MvPolynomial (Fin h) (MvPowerSeries (Fin h) ℂ) →ₐ[ℂ] MvPolynomial (Fin h) ℂ :=
  mapAlgHom (originHom h)

private theorem origin_C (x : MvPowerSeries (Fin h) ℂ) :
    originMap h (C x) = C (MvPowerSeries.constantCoeff x) := by
  change MvPolynomial.map (originHom h).toRingHom (C x) = _
  rw [MvPolynomial.map_C]
  rfl

private theorem origin_X (j : Fin h) : originMap h (X j) = X j := by
  change MvPolynomial.map (originHom h).toRingHom (X j) = _
  rw [MvPolynomial.map_X]

set_option maxHeartbeats 400000 in
private theorem inverse_coeff (pow : PolynomialPower A d V)
    (v : H.Mark) (φ : Fin h → MvPolynomial (Fin h) ℂ)
    (ψ : Fin h → MvPolynomial (Fin h) (MvPowerSeries (Fin h) ℂ))
    (letters : ∀ i, expandColumns (A.P v).val (letter ℂ h) i = aeval φ (letter ℂ h i))
    (back : ∀ j, aeval (fun l => originMap h (ψ l)) (φ j) = X j)
    (x : Request h d → ℂ) (ν : Request h d) :
    MvPowerSeries.constantCoeff ((aeval ψ (polynomial x)).coeff
      (Finsupp.equivFunOnFinite.symm ν.exp)) = ((V.P v)⁻¹.val *ᵥ x) ν := by
  have eq : originMap h (aeval ψ (polynomial x)) = polynomial ((V.P v)⁻¹.val *ᵥ x) := by
    rw [comp_aeval_apply]
    exact pow.inverse_period_polynomial v φ _ letters back x
  rw [← coeff_polynomial ((V.P v)⁻¹.val *ᵥ x) ν, ← eq]
  exact (MvPolynomial.coeff_map (originHom h).toRingHom (aeval ψ (polynomial x))
    (Finsupp.equivFunOnFinite.symm ν.exp)).symm

set_option maxHeartbeats 400000 in
/-- The signed path convention makes the required inverse that of Ωᵀ,
where Ω is the lower-right block in `AbelianPanel.Framed.period_matrix`. -/
theorem PolynomialPower.abelian_constant (pow : PolynomialPower A d V)
    (v : H.Mark) (Ω M : Matrix (Fin h) (Fin h) ℂ)
    (Z : Fin h → MvPowerSeries (Fin h) ℂ)
    (block : (A.P v).val = Matrix.fromBlocks 1
      (Matrix.of fun _ j => MvPowerSeries.constantCoeff (Z j)) 0 Ω)
    (inv : Ωᵀ * M = 1) (x : Request h d → ℂ) (ν : Request h d) :
    MvPowerSeries.constantCoeff ((aeval (fun j => ∑ l, M j l • (C (Z l) + X l))
      (polynomial x)).coeff (Finsupp.equivFunOnFinite.symm ν.exp)) =
        ((V.P v)⁻¹.val *ᵥ x) ν := by
  let c := fun j => -MvPowerSeries.constantCoeff (Z j)
  have letters : ∀ i, expandColumns (A.P v).val (letter ℂ h) i =
      aeval (ShortTranslations.affine Ωᵀ c) (letter ℂ h i) := by
    rw [block]
    exact expand_letter _ (by rintro (⟨⟩ | j) <;> simp)
  refine inverse_coeff pow v _ (fun j => ∑ l, M j l • (C (Z l) + X l)) letters ?_ x ν
  have sub : (fun j => originMap h (∑ l, M j l • (C (Z l) + X l))) =
      ShortTranslations.back M c := by
    funext j
    simp only [map_sum, map_smul, map_add, origin_C, origin_X, ShortTranslations.back,
      Matrix.mulVec, dotProduct, Pi.sub_apply, Function.comp_apply, c, map_neg, sub_neg_eq_add,
      smul_eq_C_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    change C (M j l) * (C (MvPowerSeries.constantCoeff (Z l)) + X l) =
      C (M j l) * (X l + C (MvPowerSeries.constantCoeff (Z l)))
    rw [add_comm (C (MvPowerSeries.constantCoeff (Z l)))]
  rw [sub]
  exact ShortTranslations.back_affine Ωᵀ M c inv

variable {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)}

set_option maxHeartbeats 400000 in
/-- Invert the common Kummer period by restoring the unnormalized
logarithm and dividing by the Tate period. -/
theorem CommonBoundary.torus_constant (e : CommonBoundary hz B)
    (pow : PolynomialPower B d V) (v : H.Mark) (τ : ℂˣ)
    (U : Fin h → MvPowerSeries (Fin h) ℂ) (hτ : τ.val = tatePeriod)
    (hU : ∀ j, MvPowerSeries.constantCoeff (U j) = z j v)
    (x : Request h d → ℂ) (ν : Request h d) :
    MvPowerSeries.constantCoeff ((aeval (fun j => τ⁻¹.val • (C (U j) + X j))
      (polynomial x)).coeff (Finsupp.equivFunOnFinite.symm ν.exp)) =
        ((V.P v)⁻¹.val *ᵥ x) ν := by
  refine inverse_coeff pow v _ (fun j => τ⁻¹.val • (C (U j) + X j)) (e.period_letter v) ?_ x ν
  intro j
  rw [map_sub, map_mul, aeval_C, aeval_X, aeval_C, algebraMap_eq,
    map_smul, map_add, origin_C, origin_X, hU, ← hτ, smul_eq_C_mul,
    ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul, add_comm, add_sub_cancel_right]

/-- The inverse period acts row by row on the repeated polynomial factor. -/
theorem jetSum_inverse_period (v : H.Mark) (P : Request h d → ℂ) (D : Coeff h d R → ℂ) :
    (((jetSum (R := R) V W).P v)⁻¹).val *ᵥ Sum.elim P D =
      Sum.elim ((V.P v)⁻¹.val *ᵥ P)
        (fun p => ((W.P v)⁻¹.val *ᵥ (fun j => D (p.1, j))) p.2) := by
  have hi : (glTens ((1 : GL (Request h d) ℂ), W.P v))⁻¹ =
      glTens ((1 : GL (Request h d) ℂ), (W.P v)⁻¹) := by
    rw [← _root_.map_inv glTens, Prod.inv_mk, inv_one]
  simp only [jetSum, Panel.sum_P, Panel.tensor_P, Panel.powers_P, neg_zero, zpow_zero,
    map_one, glSum_inv_val, hi, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
    zero_add, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  funext i
  rcases i with (μ | ⟨μ, ν⟩)
  · rfl
  · exact congrFun (jet_copy_mulVec (W.P v)⁻¹ D μ) ν

set_option maxHeartbeats 400000 in
/-- The constant term is the de Rham column required for the row test.
All calibrations are on the two original degree-one panels. -/
theorem relativeColumn_constant (a : PolynomialPower A d V)
    (b : PolynomialPower B (R - 1) W) (e : CommonBoundary hz B)
    (v : H.Mark) (Ω M : Matrix (Fin h) (Fin h) ℂ) (τ : ℂˣ)
    (Z U : Fin h → MvPowerSeries (Fin h) ℂ)
    (block : (A.P v).val = Matrix.fromBlocks 1
      (Matrix.of fun _ j => MvPowerSeries.constantCoeff (Z j)) 0 Ω)
    (inv : Ωᵀ * M = 1) (hτ : τ.val = tatePeriod)
    (hU : ∀ j, MvPowerSeries.constantCoeff (U j) = z j v)
    (P : Request h d → ℂ) (D : Coeff h d R → ℂ) :
    MvPowerSeries.constantCoeff ∘ relativeColumn M τ Z U P D =
      (((jetSum (R := R) V W).P v)⁻¹).val *ᵥ Sum.elim P D := by
  rw [jetSum_inverse_period]
  funext i
  rcases i with (μ | ⟨μ, ν⟩)
  · exact a.abelian_constant v Ω M Z block inv P μ
  · exact e.torus_constant b v τ U hτ hU (fun j => D (μ, j)) ν

end SectionConjecture.LogBound.PeriodFlags
