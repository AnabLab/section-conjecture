import SectionConjecture.Standard.BrauerObstruction
import TauCeti.Algebra.CrossedProduct.Splitting.Basic

/-!
# The unit cocycle of a central simple algebra

Let `K̄` be an algebraic closure of a field `k` of characteristic zero and
`φ : K̄ ⊗ D ≅ M_n(K̄)` a splitting of a finite-dimensional `k`-algebra `D`. For `σ ∈ Gal(K̄/k)` the
automorphism `φ (σ ⊗ 1) φ⁻¹ σ⁻¹` of `M_n(K̄)` is conjugation by a matrix `A_σ ∈ GL_n(K̄)`, which can
be chosen locally constant in `σ`. Then `A_σ · σ(A_τ) = c(σ, τ) A_{στ}` for a locally constant
two-cocycle `c` with values in `K̄ˣ` (`exists_splitting_unitCocycle`). Taking determinants,
`c ^ n` is a coboundary: the degree of `D` kills its Brauer class.
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti Matrix
open scoped TensorProduct

variable {k Kb : Type} [Field k] [Field Kb] [Algebra k Kb]

/-- `σ ↦ (σ ⊗ 1) z` is locally constant on `Gal(K̄/k)`. -/
theorem isLocallyConstant_congr_refl [IsAlgClosure k Kb] {D : Type} [Ring D] [Algebra k D]
    (z : Kb ⊗[k] D) : IsLocallyConstant fun σ : Gal(Kb/k) ↦
      Algebra.TensorProduct.congr σ (AlgEquiv.refl : D ≃ₐ[k] D) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    exact ((IsLocallyConstant.iff_eventually_eq _).mpr fun τ ↦
      eventually_apply_eq_gal Kb τ a).comp (· ⊗ₜ[k] x)
  | add z w hz hw =>
    simp only [map_add]
    exact hz.add hw

/-- A splitting `φ : K̄ ⊗ D ≅ M_n(K̄)` gives locally constant matrices `A_σ ∈ GL_n(K̄)`
intertwining the semilinear actions, with `A_σ · σ(A_τ) = c(σ, τ) A_{στ}` for a locally constant
two-cocycle `c`, whose `n`th power is the coboundary of `det A_σ`.
This supplies the cocycle and its annihilating exponent in the proof of the theorem of Roquette
and Lichtenbaum (J.-P. Serre, *Local Fields*, Chapter X, §5). -/
theorem exists_splitting_unitCocycle [IsAlgClosure k Kb] {D : Type} [Ring D] [Algebra k D]
    {n : ℕ} [NeZero n] (φ : Kb ⊗[k] D ≃ₐ[Kb] Matrix (Fin n) (Fin n) Kb) :
    ∃ (A : Gal(Kb/k) → GL (Fin n) Kb) (c : Gal(Kb/k) × Gal(Kb/k) → Kbˣ),
      IsLocallyConstant A ∧ c ∈ unitCocycles k Kb ∧ IsUnitCoboundary (c ^ n) ∧
      (∀ σ τ, (A σ : Matrix (Fin n) (Fin n) Kb) * (A τ : Matrix (Fin n) (Fin n) Kb).map σ =
        (c (σ, τ) : Kb) • (A (σ * τ) : Matrix (Fin n) (Fin n) Kb)) ∧
      ∀ σ (x : D), (A σ : Matrix (Fin n) (Fin n) Kb) * (φ (1 ⊗ₜ x)).map σ =
        φ (1 ⊗ₜ x) * A σ := by
  classical
  -- a conjugator that depends only on the automorphism of the matrix algebra
  let J (α : Matrix (Fin n) (Fin n) Kb ≃ₐ[Kb] Matrix (Fin n) (Fin n) Kb) : GL (Fin n) Kb :=
    if h : ∃ g : GL (Fin n) Kb, ∀ m, (g : Matrix (Fin n) (Fin n) Kb) * m *
      ((g⁻¹ : GL (Fin n) Kb) : Matrix (Fin n) (Fin n) Kb) = α m then h.choose else 1
  let A (σ : Gal(Kb/k)) : GL (Fin n) Kb := J (splittingAut φ σ)
  have hA (σ) (m : Matrix (Fin n) (Fin n) Kb) : (A σ : Matrix (Fin n) (Fin n) Kb) * m *
      ((A σ)⁻¹ : GL (Fin n) Kb) = splittingAut φ σ m := by
    have h : ∃ g : GL (Fin n) Kb, ∀ m, (g : Matrix (Fin n) (Fin n) Kb) * m *
        ((g⁻¹ : GL (Fin n) Kb) : Matrix (Fin n) (Fin n) Kb) = splittingAut φ σ m :=
      ⟨splittingConjugator φ σ, fun m ↦ by
        rw [Matrix.coe_units_inv]
        exact splittingConjugator_mul_mul_inv φ σ m⟩
    simp only [A, J, dite_eq_left h]
    exact h.choose_spec m
  have hsingle (σ : Gal(Kb/k)) (i j : Fin n) : splittingAut φ σ (Matrix.single i j 1) =
      φ (Algebra.TensorProduct.congr σ .refl (φ.symm (Matrix.single i j 1))) := by
    rw [splittingAut_apply]
    congr 3
    rw [Matrix.map_single, map_one]
  have hAloc : IsLocallyConstant A := by
    have h1 : IsLocallyConstant fun σ : Gal(Kb/k) ↦ splittingAut φ σ := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr fun τ ↦ ?_
      filter_upwards [Filter.eventually_all.mpr fun i : Fin n ↦ Filter.eventually_all.mpr
        fun j : Fin n ↦ (IsLocallyConstant.iff_eventually_eq _).mp
          (isLocallyConstant_congr_refl (φ.symm (Matrix.single i j 1))) τ] with σ hσ
      have h2 : (splittingAut φ σ).toLinearMap = (splittingAut φ τ).toLinearMap := by
        refine (Matrix.stdBasis Kb (Fin n) (Fin n)).ext fun p ↦ ?_
        rw [Matrix.stdBasis_eq_single]
        exact (hsingle σ _ _).trans ((congrArg φ (hσ p.1 p.2)).trans (hsingle τ _ _).symm)
      exact AlgEquiv.ext fun m ↦ LinearMap.congr_fun h2 m
    exact h1.comp J
  let w := TwoCocycle.ofConjugators φ A hA
  let c : Gal(Kb/k) × Gal(Kb/k) → Kbˣ := fun p ↦ (w.toFun p.1 p.2)⁻¹
  have hscalar (σ τ) : A σ * GeneralLinearGroup.map (σ : Kb →+* Kb) (A τ) =
      GeneralLinearGroup.scalar (Fin n) (c (σ, τ)) * A (σ * τ) := by
    rw [← TwoCocycle.scalar_ofConjugators_mul φ A hA σ τ, ← mul_assoc, ← map_mul,
      inv_mul_cancel, map_one, one_mul]
  have hmul (σ τ) : (A σ : Matrix (Fin n) (Fin n) Kb) *
      (A τ : Matrix (Fin n) (Fin n) Kb).map σ =
        (c (σ, τ) : Kb) • (A (σ * τ) : Matrix (Fin n) (Fin n) Kb) := by
    have h1 := congrArg (Units.val : GL (Fin n) Kb → Matrix (Fin n) (Fin n) Kb) (hscalar σ τ)
    rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal, Matrix.smul_mul, one_mul] at h1
    exact h1
  have hcloc : IsLocallyConstant c := by
    refine IsLocallyConstant.desc c (GeneralLinearGroup.scalar (Fin n)) ?_
      (GeneralLinearGroup.scalar_injective (n := Fin n))
    have h1 : (GeneralLinearGroup.scalar (Fin n) ∘ c) = fun p : Gal(Kb/k) × Gal(Kb/k) ↦
        A p.1 * GeneralLinearGroup.map (p.1 : Kb →+* Kb) (A p.2) / A (p.1 * p.2) :=
      funext fun p ↦ eq_div_of_mul_eq' (hscalar p.1 p.2).symm
    rw [h1]
    have h2 (B : GL (Fin n) Kb) : IsLocallyConstant fun σ : Gal(Kb/k) ↦
        GeneralLinearGroup.map (σ : Kb →+* Kb) B := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr fun τ ↦ ?_
      filter_upwards [Filter.eventually_all.mpr fun i : Fin n ↦ Filter.eventually_all.mpr
        fun j : Fin n ↦ eventually_apply_eq_gal Kb τ (B i j)] with σ hσ
      exact Units.ext (Matrix.ext hσ)
    exact ((hAloc.comp_continuous continuous_fst).mul (isLocallyConstant_apply_snd h2 hAloc)).div
      (hAloc.comp_continuous continuous_mul)
  refine ⟨A, c, hAloc, ⟨hcloc, fun σ τ ρ ↦ ?_⟩,
    ⟨fun σ ↦ GeneralLinearGroup.det (A σ), hAloc.comp _, fun σ τ ↦ Units.ext ?_⟩, hmul,
    fun σ x ↦ ?_⟩
  · have h1 := congrArg (·⁻¹) (w.isMulCocycle₂ σ τ ρ)
    have h2 : σ • w.toFun τ ρ = unitsAct σ (w.toFun τ ρ) := Units.ext rfl
    simp only [mul_inv, h2] at h1
    simpa only [c, map_inv] using h1.symm
  · have h1 := congrArg Matrix.det (hmul σ τ)
    rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at h1
    refine Eq.trans h1.symm ((mul_comm _ _).trans ?_)
    exact congrArg (· * _) ((σ : Kb →+* Kb).map_det (A τ : Matrix (Fin n) (Fin n) Kb)).symm
  · have h1 := hA σ ((φ (1 ⊗ₜ x)).map σ)
    rw [splittingAut_map, AlgEquiv.symm_apply_apply, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul] at h1
    have h2 : φ ((σ : Kb →ₐ[k] Kb) 1 ⊗ₜ (AlgEquiv.refl : D ≃ₐ[k] D).toAlgHom x) = φ (1 ⊗ₜ x) := by
      rw [map_one]
      rfl
    have h3 := h1.trans h2
    conv_rhs => rw [← h3]
    rw [mul_assoc _ _ (A σ : Matrix (Fin n) (Fin n) Kb), Units.inv_mul, mul_one]

end SectionConjecture.Standard
