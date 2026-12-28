import SectionConjecture.LogBound.PeriodFlags.FixedVariables
import SectionConjecture.LogBound.PeriodFlags.HolomorphicDrape
import SectionConjecture.LogBound.PeriodFlags.RelativePeriodColumn

/-!
# The abelian coefficient flag from the holomorphic periods

For the untwisted coefficient system of Lemma 14.3, one needs to
identify only the holomorphic generators in the affine marking. After
applying the inverse period matrix, substitution fixes these generators.
The first Hodge index therefore cannot decrease, and equality of the
dimensions gives equality of the two flags.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open FlagInterpolation Matrix MvPolynomial ProductRelations JointPlan.Centres Module

variable {H : Hall} {h d : ℕ} {e : Even h}
    {A : Panel 2 H (Unit ⊕ Fin h)} {V : Panel 2 H (Request h d)}

private theorem rank_flag {I : Type} [Fintype I] [DecidableEq I]
    (b : Basis I ℂ (I → ℂ)) (t : I → ℤ) (k : ℤ) :
    finrank ℂ (Submodule.span ℂ (b '' {i | k ≤ t i})) =
      finrank ℂ (std (R := ℂ) t k) := by
  classical
  let S := {i : I | k ≤ t i}
  have hcol (i : I) : (1 : Matrix I I ℂ).col i = Pi.basisFun ℂ I i := by
    rw [Pi.basisFun_apply]
    funext j
    change (1 : Matrix I I ℂ) j i = _
    simp [Matrix.one_apply, Pi.single_apply]
  have hb : LinearIndependent ℂ (fun i : S => b i) :=
    b.linearIndependent.comp _ Subtype.val_injective
  have hi : LinearIndependent ℂ (fun i : S => (1 : Matrix I I ℂ).col i) := by
    have eq : (fun i : S => (1 : Matrix I I ℂ).col i) =
        (fun i : S => Pi.basisFun ℂ I i) := funext fun i => hcol i
    rw [eq]
    exact (Pi.basisFun ℂ I).linearIndependent.comp _ Subtype.val_injective
  rw [Set.image_eq_range, (Shows.one (R := ℂ) (d := t)).span k]
  exact (finrank_span_eq_card hb).trans (finrank_span_eq_card hi).symm

private theorem fixed_column (m : PeriodMarking e)
    (ψ : Fin h → MvPolynomial (Fin h) ℂ)
    (fixes : ∀ i : Fin h, i.val < h / 2 → aeval ψ (m.coord (X i)) = X i)
    (ν μ : Request h d) (lt : firstGrade μ < firstGrade ν) :
    (aeval ψ (polynomial ((m.coefficients d).basis ν))).coeff
      (Finsupp.equivFunOnFinite.symm μ.exp) = 0 := by
  change (aeval ψ (polynomial (periodBasis d m.coord m.degree ν))).coeff _ = _
  rw [polynomial_periodBasis]
  apply coeff_eq_zero_of_fixed_variables (fun i : Fin h => i.val < h / 2)
    ((aeval ψ).comp m.coord.toAlgHom) fixes
  unfold firstGrade symmetricBidegree at lt
  exact_mod_cast lt

set_option maxHeartbeats 400000 in
/-- Equality at a mark only requires matching the first half of the
period coordinates. No condition on the complementary lifts is needed. -/
theorem PolynomialPower.marked_hodge_flag (pow : PolynomialPower A d V)
    (v : H.Mark) (m : PeriodMarking e)
    (base : ∀ k, A.drape v k = std (holomorphicGrade h) k)
    (Ω M : Matrix (Fin h) (Fin h) ℂ) (ℓ : Fin h → ℂ)
    (block : (A.P v).val = Matrix.fromBlocks 1 (Matrix.of fun _ j => ℓ j) 0 Ω)
    (inv : Ωᵀ * M = 1)
    (match₁ : ∀ i : Fin h, i.val < h / 2 →
      m.coord (X i) = ShortTranslations.affine Ωᵀ (-ℓ) i) :
    (V.fiber v).F = (m.coefficients d).mhs.F := by
  let φ := ShortTranslations.affine Ωᵀ (-ℓ)
  let ψ := ShortTranslations.back M (-ℓ)
  have letters : ∀ i, expandColumns (A.P v).val (letter ℂ h) i =
      aeval φ (letter ℂ h i) := by
    rw [block]
    exact expand_letter _ (by rintro (⟨⟩ | j) <;> simp)
  have back (j : Fin h) : aeval ψ (φ j) = X j :=
    ShortTranslations.back_affine Ωᵀ M (-ℓ) inv j
  have fixes (i : Fin h) (hi : i.val < h / 2) : aeval ψ (m.coord (X i)) = X i := by
    rw [match₁ i hi]
    exact back i
  funext k
  have hd := pow.holomorphic_drape v base k
  change (V.fiber v).F k = Submodule.span ℂ ((m.coefficients d).basis '' {ν | k ≤ firstGrade ν})
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.span_le]
    rintro _ ⟨ν, hν, rfl⟩
    have mem : (V.P v)⁻¹.val *ᵥ ((m.coefficients d).basis ν) ∈ V.drape v k := by
      rw [hd, mem_std]
      intro μ hμ
      rw [← coeff_polynomial ((V.P v)⁻¹.val *ᵥ ((m.coefficients d).basis ν)) μ,
        ← pow.inverse_period_polynomial v φ ψ letters back]
      exact fixed_column m ψ fixes ν μ (lt_of_lt_of_le hμ hν)
    rwa [Panel.drape, mem_glSub, inv_inv, gl_mulVec_inv_cancel] at mem
  · rw [rank_flag, ← hd, V.rank_drape]

end SectionConjecture.LogBound.PeriodFlags
