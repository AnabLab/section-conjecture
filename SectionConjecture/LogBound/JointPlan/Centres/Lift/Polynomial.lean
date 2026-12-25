import SectionConjecture.LogBound.JointPlan.Centres.Pair
import SectionConjecture.LogBound.JointPlan.Centres.Dormant
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.PolynomialSubstitutionDegree

/-!
# Monomial bases on the relative polynomial system

The weight filtration of Lemma 14.3 (`lem:coefs`) is the total degree
filtration in affine period coordinates. An affine coordinate change
preserves the filtration and transports its monomial basis.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

open MvPolynomial Module

noncomputable section

variable {h d : ℕ}

private theorem exponent_sum (ν : Request h d) :
    (Finsupp.equivFunOnFinite.symm ν.exp).sum (fun _ i => i) = ν.degree := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

private theorem polynomial_single (ν : Request h d) :
    polynomial (Pi.single ν (1 : ℂ)) = monomial (Finsupp.equivFunOnFinite.symm ν.exp) 1 := by
  classical
  unfold polynomial
  rw [Finset.sum_eq_single ν]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private def polynomialLinear (h d : ℕ) :
    (Request h d → ℂ) →ₗ[ℂ] MvPolynomial (Fin h) ℂ where
  toFun := polynomial
  map_add' _ _ := by simp [polynomial, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [polynomial, Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

private def readCoefficients (h d : ℕ) :
    MvPolynomial (Fin h) ℂ →ₗ[ℂ] (Request h d → ℂ) :=
  LinearMap.pi fun ν => lcoeff ℂ (Finsupp.equivFunOnFinite.symm ν.exp)

private theorem polynomial_readCoefficients (p : MvPolynomial (Fin h) ℂ)
    (hp : p.totalDegree ≤ d) : polynomial (readCoefficients h d p) = p := by
  apply MvPolynomial.ext
  intro m
  by_cases hm : m.sum (fun _ i => i) ≤ d
  · let ν : Request h d := ⟨m, by rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hm⟩
    have he : Finsupp.equivFunOnFinite.symm ν.exp = m :=
      Finsupp.equivFunOnFinite_symm_coe m
    have hh := coeff_polynomial (readCoefficients h d p) ν
    rw [he] at hh
    change _ = p.coeff (Finsupp.equivFunOnFinite.symm ν.exp) at hh
    rwa [he] at hh
  · have hlt : d < m.sum (fun _ i => i) := Nat.lt_of_not_ge hm
    rw [coeff_eq_zero_of_totalDegree_lt ((totalDegree_polynomial _).trans_lt hlt),
      coeff_eq_zero_of_totalDegree_lt (hp.trans_lt hlt)]

open OAI.ArithmeticGeometry.OrdinaryLocus.Openness.PolynomialSubstitutionDegree.Construction in
private theorem totalDegree_period_le
    (u : MvPolynomial (Fin h) ℂ ≃ₐ[ℂ] MvPolynomial (Fin h) ℂ)
    (hu : ∀ i, (u (X i)).totalDegree ≤ 1) (p : MvPolynomial (Fin h) ℂ) :
    (u p).totalDegree ≤ p.totalDegree := by
  have hp := totalDegree_aeval_le (fun i => u (X i)) 1 hu p
  have he : u.toAlgHom = aeval (fun i => u (X i)) := aeval_unique u.toAlgHom
  rwa [← he, mul_one] at hp

private def periodLinear (d : ℕ)
    (u : MvPolynomial (Fin h) ℂ ≃ₐ[ℂ] MvPolynomial (Fin h) ℂ) :
    (Request h d → ℂ) →ₗ[ℂ] (Request h d → ℂ) :=
  (readCoefficients h d).comp (u.toLinearEquiv.toLinearMap.comp (polynomialLinear h d))

private theorem polynomial_periodLinear
    (u : MvPolynomial (Fin h) ℂ ≃ₐ[ℂ] MvPolynomial (Fin h) ℂ)
    (hu : ∀ i, (u (X i)).totalDegree ≤ 1) (f : Request h d → ℂ) :
    polynomial (periodLinear d u f) = u (polynomial f) :=
  polynomial_readCoefficients _ ((totalDegree_period_le u hu _).trans (totalDegree_polynomial f))

private def periodEquiv (d : ℕ)
    (u : MvPolynomial (Fin h) ℂ ≃ₐ[ℂ] MvPolynomial (Fin h) ℂ)
    (hu : ∀ i, (u (X i)).totalDegree ≤ 1) :
    (Request h d → ℂ) ≃ₗ[ℂ] (Request h d → ℂ) :=
  LinearEquiv.ofInjectiveEndo (periodLinear d u) fun f g hfg => by
    have hp := congrArg polynomial hfg
    rw [polynomial_periodLinear u hu, polynomial_periodLinear u hu] at hp
    have hp' := u.injective hp
    funext ν
    rw [← coeff_polynomial f ν, ← coeff_polynomial g ν, hp']

/-- The basis of the relative polynomial system in Lemma 14.3
(`lem:coefs`), induced by an affine change of period coordinates. -/
def periodBasis (d : ℕ)
    (u : MvPolynomial (Fin h) ℂ ≃ₐ[ℂ] MvPolynomial (Fin h) ℂ)
    (hu : ∀ i, (u (X i)).totalDegree ≤ 1) :
    Basis (Request h d) ℂ (Request h d → ℂ) :=
  (Pi.basisFun ℂ (Request h d)).map (periodEquiv d u hu)

/-- Each vector in the basis of Lemma 14.3 is the corresponding
monomial in the new coordinates. -/
theorem polynomial_periodBasis
    (d : ℕ) (u : MvPolynomial (Fin h) ℂ ≃ₐ[ℂ] MvPolynomial (Fin h) ℂ)
    (hu : ∀ i, (u (X i)).totalDegree ≤ 1) (ν : Request h d) :
    polynomial (periodBasis d u hu ν) = u (monomial (Finsupp.equivFunOnFinite.symm ν.exp) 1) := by
  change polynomial (periodLinear d u (Pi.basisFun ℂ (Request h d) ν)) = _
  rw [Pi.basisFun_apply, polynomial_periodLinear u hu, polynomial_single]

private theorem weight_set_eq_image (w : ℤ) :
    {f : Request h d → ℂ | ∃ ν : Request h d, (ν.degree : ℤ) ≤ w ∧ f = Pi.single ν (1 : ℂ)} =
      Pi.basisFun ℂ (Request h d) '' {ν | (ν.degree : ℤ) ≤ w} := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_image, Pi.basisFun_apply, eq_comm]

/-- At each nonnegative weight, the weight step of Lemma 14.3 is
exactly the polynomials of total degree at most that weight. -/
theorem mem_weight_iff_totalDegree (w : ℤ) (hw : 0 ≤ w) (f : Request h d → ℂ) :
    f ∈ Submodule.span ℂ {f | ∃ ν : Request h d, (ν.degree : ℤ) ≤ w ∧ f = Pi.single ν (1 : ℂ)} ↔
      ((polynomial f).totalDegree : ℤ) ≤ w := by
  rw [weight_set_eq_image, (Pi.basisFun ℂ (Request h d)).mem_span_image]
  constructor
  · intro hf
    suffices hd : (polynomial f).totalDegree ≤ w.toNat by omega
    apply totalDegree_finsetSum_le
    intro ν _
    by_cases hz : f ν = 0
    · simp [hz]
    · have hν : (ν.degree : ℤ) ≤ w := hf
        (Finsupp.mem_support_iff.mpr (by simpa only [Pi.basisFun_repr] using hz))
      have hd := totalDegree_monomial_le (Finsupp.equivFunOnFinite.symm ν.exp) (f ν)
      rw [Function.id_def, exponent_sum] at hd
      exact hd.trans (by omega)
  · intro hf ν hν
    have hne : f ν ≠ 0 := by
      simpa only [Pi.basisFun_repr] using Finsupp.mem_support_iff.mp hν
    have hm : Finsupp.equivFunOnFinite.symm ν.exp ∈ (polynomial f).support :=
      mem_support_iff.mpr (by
        change MvPolynomial.coeff _ (polynomial f) ≠ 0
        rwa [coeff_polynomial])
    have hd := le_totalDegree hm
    rw [exponent_sum] at hd
    exact show (ν.degree : ℤ) ≤ w by omega

/-- The period basis induces the prescribed weight filtration of
Lemma 14.3, including the zero weight steps below degree zero. -/
theorem span_periodBasis_weight
    (d : ℕ) (u : MvPolynomial (Fin h) ℂ ≃ₐ[ℂ] MvPolynomial (Fin h) ℂ)
    (hu : ∀ i, (u (X i)).totalDegree ≤ 1) (w : ℤ) :
    Submodule.span ℂ (periodBasis d u hu '' {ν | (ν.degree : ℤ) ≤ w}) =
      Submodule.span ℂ {f | ∃ ν : Request h d, (ν.degree : ℤ) ≤ w ∧ f = Pi.single ν (1 : ℂ)} := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨ν, hν, rfl⟩
    change (ν.degree : ℤ) ≤ w at hν
    have hw : 0 ≤ w := (Int.natCast_nonneg ν.degree).trans hν
    apply (mem_weight_iff_totalDegree w hw _).mpr
    rw [polynomial_periodBasis]
    have hd := (totalDegree_period_le u hu _).trans
      (totalDegree_monomial_le (Finsupp.equivFunOnFinite.symm ν.exp) (1 : ℂ))
    rw [Function.id_def, exponent_sum] at hd
    omega
  · rw [weight_set_eq_image]
    change Module.finrank ℂ
        (Submodule.span ℂ ((periodEquiv d u hu ∘ Pi.basisFun ℂ (Request h d)) ''
          {ν | (ν.degree : ℤ) ≤ w})) = _
    rw [Set.image_comp, Submodule.span_image_linearEquiv]
    exact (periodEquiv d u hu).finrank_map_eq _

end

end SectionConjecture.LogBound.JointPlan.Centres
