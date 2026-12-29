import SectionConjecture.Curves.Pi1
import SectionConjecture.Standard.BrauerLocalGlobal
import SectionConjecture.Standard.DecompositionFieldLimit
import TauCeti.Algebra.Central.BaseChange
import TauCeti.Algebra.CentralSimple.TensorProduct
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# A central division algebra of prime degree over the decomposition fields of a p-adic curve

Let `D` be a central division algebra of prime degree `ℓ` over a finite extension `k` of `ℚ_p`,
and `M` a finite extension of the function field `F` of a curve over `k` such that `D ⊗_k M` is a
domain.
By Pop's local–global principle for `Br(M)` (`exists_matrix_algEquiv_of_forall_decompositionField`)
`D ⊗_k M^h_W` is no matrix algebra for some valuation ring `W` over the `p`-adic valuation of `k`.
Since `ℓ` is prime, it is a domain (`exists_matrix_algEquiv_of_not_isDomain`).
-/

open scoped TensorProduct

namespace SectionConjecture.Standard.BrauerDecompositionField

open _root_.ValuationSubring IntermediateField

/-- A central simple algebra of prime degree is a domain or a matrix algebra over the centre. -/
theorem exists_matrix_algEquiv_of_not_isDomain {K : Type*} [Field K] (A : Type*) [Ring A]
    [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hA : Module.finrank K A = ℓ ^ 2) (h : ¬ IsDomain A) :
    ∃ n : ℕ, Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨n, hn, D, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A
  have hdim : n * n * Module.finrank K D = ℓ ^ 2 := by
    rw [← hA, e.toLinearEquiv.finrank_eq, Module.finrank_matrix]
    simp
  have hdvd : n ∣ ℓ := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨_, by rw [sq n, hdim]⟩
  rcases (Nat.dvd_prime hℓ).mp hdvd with rfl | rfl
  · refine absurd (Function.Injective.isDomain (f := (Matrix.uniqueRingEquiv.toRingHom.comp
      e.toRingEquiv.toRingHom : A →+* D)) ?_) h
    exact Matrix.uniqueRingEquiv.injective.comp e.injective
  · have hD : Module.finrank K D = 1 := by
      rw [sq] at hdim
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hℓ.pos hℓ.pos) (hdim.trans (mul_one _).symm)
    have hbij : Function.Bijective (Algebra.ofId K D) :=
      ⟨(algebraMap K D).injective, fun x => by
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : D) one_ne_zero).mp hD x
        exact ⟨c, by rw [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, hc]⟩⟩
    exact ⟨n, ⟨e.trans (AlgEquiv.ofBijective _ hbij).symm.mapMatrix⟩⟩

/-- A matrix algebra of dimension greater than one is no domain. -/
theorem not_isDomain_of_matrix_algEquiv {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
    (hA : 1 < Module.finrank K A) {n : ℕ} (e : A ≃ₐ[K] Matrix (Fin n) (Fin n) K) :
    ¬ IsDomain A := by
  intro _
  have hdim : Module.finrank K A = n * n := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix]
    simp
  have hn : 1 < n := by
    by_contra! h
    have : n * n ≤ 1 * 1 := Nat.mul_le_mul h h
    omega
  have : IsDomain (Matrix (Fin n) (Fin n) K) := e.symm.toMulEquiv.isDomain
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, hn⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have h0 : Matrix.single i j (1 : K) * Matrix.single i j 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _
  have h1 : Matrix.single i j (1 : K) i j = 0 := by rw [mul_self_eq_zero.mp h0, Matrix.zero_apply]
  simp at h1

/-- **The case of a function field.** Let `M` be a finite extension of the function field `F` of a
curve over `k`. If the central division algebra `D` of prime degree over `k` stays a domain over
`M`, then it does so over the decomposition field over `M` of some valuation ring of `Ω` over the
`p`-adic valuation of `k`. -/
theorem exists_valuation_of_finiteDimensional (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] {F : Type} [Field F] [Algebra k F]
    (hF : IsCurveFunctionField k F) (M : IntermediateField F (Ω F)) [FiniteDimensional F M]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Type) [DivisionRing D] [Algebra k D] [Algebra.IsCentral k D]
    [FiniteDimensional k D] (hD : Module.finrank k D = ℓ ^ 2) (hM : IsDomain (D ⊗[k] M)) :
    ∃ W : ValuationSubring (Ω F),
      (∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W) ∧
      (p : Ω F)⁻¹ ∉ W ∧
      IsDomain (D ⊗[k] fixedField (decompositionSubgroup F W ⊓ M.fixingSubgroup)) := by
  have : IsScalarTower k M (Ω F) := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k F (Ω F), IsScalarTower.algebraMap_apply k F M]
    rfl
  have : Algebra.IsAlgebraic M (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) M
  have : IsAlgClosure M (Ω F) := ⟨inferInstance, inferInstance⟩
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have hFM : TauCeti.IsFunctionField k M :=
    have := hF.isFunctionField
    (show TauCeti.IsFunctionField k F from this.exists_finite).finite_extension
  by_contra! hne
  -- `D` splits over all decomposition fields, hence over `M`
  obtain ⟨n, ⟨e⟩⟩ := exists_matrix_algEquiv_of_forall_decompositionField p k M hFM (Ω F)
    (M ⊗[k] D) fun W hW hpW => by
      let E' := fixedField (decompositionSubgroup M W)
      let E := fixedField (decompositionSubgroup F W ⊓ M.fixingSubgroup)
      have : IsScalarTower k M E' := inferInstance
      have hmem (x : E) : (x : Ω F) ∈ E' := by
        rintro ⟨σ, hσ⟩
        refine x.2 ⟨σ.restrictScalars F, hσ, ?_⟩
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun m hm => σ.commutes ⟨m, hm⟩
      let φ : E →ₐ[k] E' :=
        { toFun := fun x => ⟨x, hmem x⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl
          commutes' := fun a => Subtype.ext (by
            change algebraMap k (Ω F) a = algebraMap M (Ω F) (algebraMap k M a)
            exact IsScalarTower.algebraMap_apply k M (Ω F) a) }
      have hsplit : ¬ IsDomain (E' ⊗[M] (M ⊗[k] D)) := fun _ => by
        refine hne W (fun a ha => ?_) hpW ?_
        · rw [IsScalarTower.algebraMap_apply k M (Ω F)]
          exact hW a ha
        · have : IsDomain (E' ⊗[k] D) :=
            ((Algebra.TensorProduct.congr (Algebra.TensorProduct.rid M M E').symm
              (AlgEquiv.refl : D ≃ₐ[k] D)).trans
              (Algebra.TensorProduct.assoc k M M E' M D)).toMulEquiv.isDomain
          have : IsDomain (D ⊗[k] E') :=
            (Algebra.TensorProduct.comm k D E').toMulEquiv.isDomain
          have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id k D) φ) :=
            Module.Flat.lTensor_preserves_injective_linearMap (M := D) φ.toLinearMap φ.injective
          exact hinj.isDomain (Algebra.TensorProduct.map (AlgHom.id k D) φ).toRingHom
      exact exists_matrix_algEquiv_of_not_isDomain (E' ⊗[M] (M ⊗[k] D)) hℓ
        (by rw [Module.finrank_baseChange, Module.finrank_baseChange, hD]) hsplit
  refine not_isDomain_of_matrix_algEquiv ?_ e
    (Algebra.TensorProduct.comm k M D).toMulEquiv.isDomain
  rw [Module.finrank_baseChange, hD]
  exact Nat.one_lt_pow two_ne_zero hℓ.one_lt

end SectionConjecture.Standard.BrauerDecompositionField
