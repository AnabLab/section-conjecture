import SectionConjecture.LogBound.PeriodFlags.HorizontalPolynomial
import SectionConjecture.LogBound.PeriodFlags.RelativeRowTaylor
import SectionConjecture.LogBound.JointPlan.Centres.Dormant

/-!
# The horizontal derivative equations in the two relative blocks

Both blocks start with constant complex polynomials. Differentiate their
translated coefficients in the ring of series itself. The matrices of
partial differentiation have rational entries, so this step needs no map
from the generic function field to the series ring.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open JointPlan.Centres MvPolynomial Matrix

variable {h d R : ℕ}

private abbrev CoefficientRing (h : ℕ) := MvPowerSeries (Fin h) ℂ

private theorem jetPartial_scalar (j : Fin h) (a : ℂ) :
    jetPartial j (algebraMap ℂ (CoefficientRing h) a) = 0 := by
  change MvPowerSeries.pderiv j (algebraMap ℂ (CoefficientRing h) a) = 0
  exact Derivation.map_algebraMap _ _

private theorem translated_map (M : Matrix (Fin h) (Fin h) ℂ) (Z : Fin h → (CoefficientRing h))
    (p : MvPolynomial (Fin h) ℂ) :
    aeval (fun i => ∑ l, M.map (algebraMap ℂ (CoefficientRing h)) i l • (C (Z l) + X l))
        (MvPolynomial.map (algebraMap ℂ (CoefficientRing h)) p) =
      aeval (fun i => ∑ l, M i l • (C (Z l) + X l)) p := by
  simp only [Matrix.map_apply, IsScalarTower.algebraMap_smul (CoefficientRing h)]
  rw [aeval_def, aeval_def, eval₂_map,
    ← IsScalarTower.algebraMap_eq ℂ (CoefficientRing h) (MvPolynomial (Fin h) (CoefficientRing h))]

set_option maxHeartbeats 400000 in
private theorem translated_coeff_partial (M : Matrix (Fin h) (Fin h) ℂ)
    (Z : Fin h → (CoefficientRing h)) (p : MvPolynomial (Fin h) ℂ) (hp : p.totalDegree ≤ d) (j : Fin h) :
    let F := aeval (fun i => ∑ l, M i l • (C (Z l) + X l)) p
    let x := fun μ : Request h d => F.coeff (Finsupp.equivFunOnFinite.symm μ.exp)
    jetPartial j ∘ x =
      (∑ l, jetPartial j (Z l) • (diffMat (Request.exp (h := h) (d := d)) l :
        Matrix _ _ ℚ).map (algebraMap ℚ (CoefficientRing h))) *ᵥ x := by
  let ρ := algebraMap ℂ (CoefficientRing h)
  have hM (i l : Fin h) : jetPartial j (M.map ρ i l) = 0 := jetPartial_scalar j _
  have hc (m : Fin h →₀ ℕ) : jetPartial j ((MvPolynomial.map ρ p).coeff m) = 0 := by
    exact (congrArg (jetPartial j) (MvPolynomial.coeff_map ρ p m)).trans (jetPartial_scalar j _)
  have hd : (MvPolynomial.map ρ p).totalDegree ≤ p.totalDegree := by
    unfold MvPolynomial.totalDegree
    exact Finset.sup_mono (support_map_subset ρ p)
  have hf := HorizontalPolynomial.translated Z (M.map ρ) hM hc
  have hb := (HorizontalPolynomial.translated_degree Z (M.map ρ) (MvPolynomial.map ρ p)).trans
    (hd.trans hp)
  have e := HorizontalPolynomial.coefficients (algebraMap ℚ (CoefficientRing h)) hf hb
  rw [translated_map M Z p] at e
  exact e

variable (M : Matrix (Fin h) (Fin h) ℂ) (τ : ℂˣ) (Z U : Fin h → (CoefficientRing h))
    (P : Request h d → ℂ) (D : Coeff h d R → ℂ) (j : Fin h)

/-- The Lie block differentiates in the direction of the logarithm
before the constant inverse period matrix is applied. -/
theorem relativeColumn_lie_deriv :
    jetPartial j ∘ (fun ν => relativeColumn M τ Z U P D (.inl ν)) =
      (∑ l, jetPartial j (Z l) • (diffMat (Request.exp (h := h) (d := d)) l :
        Matrix _ _ ℚ).map (algebraMap ℚ (CoefficientRing h))) *ᵥ
        (fun ν => relativeColumn M τ Z U P D (.inl ν)) :=
  translated_coeff_partial M Z (polynomial P) (totalDegree_polynomial P) j

/-- In each torus block the direction is the derivative of the raw
logarithm. The constant inverse Tate period scales both summands. -/
theorem relativeColumn_torus_deriv (μ : Request h d) :
    jetPartial j ∘ (fun ν => relativeColumn M τ Z U P D (.inr (μ, ν))) =
      (∑ l, jetPartial j (U l) • (diffMat (Request.exp (h := h) (d := R - 1)) l :
        Matrix _ _ ℚ).map (algebraMap ℚ (CoefficientRing h))) *ᵥ
        (fun ν => relativeColumn M τ Z U P D (.inr (μ, ν))) := by
  let N := Matrix.diagonal fun _ : Fin h => τ⁻¹.val
  have hN : (fun i => ∑ l, N i l • (C (U l) + X l)) =
      (fun i => τ⁻¹.val • (C (U i) + X i)) := by
    funext i
    rw [Finset.sum_eq_single i]
    · simp [N]
    · intro l _ hli
      simp [N, Ne.symm hli]
    · simp
  have hd : (Extension.row D μ).totalDegree ≤ R - 1 :=
    totalDegree_polynomial (fun ν : Request h (R - 1) => D (μ, ν))
  have e := translated_coeff_partial N U (Extension.row D μ) hd j
  rw [hN] at e
  exact e

end SectionConjecture.LogBound.PeriodFlags
