import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.NoetherNormalization

/-!
# Generic Noether normalization

Let `A` be a domain and `B` a finitely generated `A`-algebra into which `A` injects. After
inverting a nonzero element of `A`, the algebra `B` becomes finite over a polynomial ring over `A`
(`exists_algebraicIndependent_isIntegral_smul`). The proof applies Noether normalization over the
fraction field `F` of `A` (`exists_integral_inj_algHom_of_fg`) to `F ⊗[A] B`, the localization of
`B` at the nonzero elements of `A`, rescales the variables so that they come from `B`, and clears
the denominators of the integral equations of finitely many generators of `B`.
-/

open MvPolynomial TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace SectionConjecture.Standard

/-- **Standard result.** Generic Noether normalization. Let `A` be a domain and `A → B` an
injective ring map of finite type. Then there are elements `t₁, …, t_d` of `B`, algebraically
independent over `A`, and a nonzero `f ∈ A` such that `B_f` is finite over `A_f[t₁, …, t_d]`.
As `B` is of finite type over `A`, this says that every `x ∈ B` has a multiple `f ^ m • x` that is
integral over `A[t₁, …, t_d]`, which is the form stated here.

This is [Stacks, Tag 07NA] (Lemma 10.115.7): there is a factorization
`A → A[t₁, …, t_d] → B' → B` by injective maps with `B'` finite over `A[t₁, …, t_d]` and
`B'_f ≅ B_f` for some nonzero `f ∈ A`.

Searched Mathlib (`Mathlib.RingTheory.NoetherNormalization` has Noether normalization over a
field only), TauCeti, openai/math and this project for a version over a domain: none found. -/
theorem exists_algebraicIndependent_isIntegral_smul (A B : Type*) [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B] [FaithfulSMul A B] [Algebra.FiniteType A B] :
    ∃ (d : ℕ) (t : Fin d → B) (f : A), f ≠ 0 ∧ AlgebraicIndependent A t ∧
      ∀ x : B, ∃ m : ℕ, IsIntegral (Algebra.adjoin A (Set.range t)) (f ^ m • x) := by
  classical
  let F := FractionRing A
  let L := F ⊗[A] B
  let M := nonZeroDivisors A
  have hM (a : A) (ha : a ∈ M) : algebraMap A B a ≠ 0 := fun h ↦ nonZeroDivisors.ne_zero ha
    ((FaithfulSMul.algebraMap_injective A B).eq_iff.mp (h.trans (map_zero _).symm))
  have : Nontrivial L := by
    refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
    have h1 : algebraMap B L 1 = 0 := by rw [map_one]; exact h.symm
    obtain ⟨⟨m, hm⟩, hm1⟩ :=
      (IsLocalization.map_eq_zero_iff (Algebra.algebraMapSubmonoid B M) L 1).mp h1
    obtain ⟨a, ha, rfl⟩ := hm
    exact hM a ha (by simpa using hm1)
  -- Noether normalization over the fraction field.
  obtain ⟨s, g₀, hg₀inj, hg₀int⟩ := exists_integral_inj_algHom_of_fg F L
  have hsurj (i : Fin s) : ∃ (b : B) (a : A), a ∈ M ∧
      g₀ (X i) * algebraMap B L (algebraMap A B a) = algebraMap B L b := by
    obtain ⟨⟨b, ⟨_, a, ha, rfl⟩⟩, h⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid B M) (g₀ (X i))
    exact ⟨b, a, ha, h⟩
  choose t a ha hta using hsurj
  -- Rescale the variables so that they come from `B`.
  let u : Fin s → F := fun i ↦ algebraMap A F (a i)
  have hu (i : Fin s) : u i ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (ha i)
  let σ : MvPolynomial (Fin s) F →ₐ[F] MvPolynomial (Fin s) F := aeval fun i ↦ C (u i) * X i
  let σ' : MvPolynomial (Fin s) F →ₐ[F] MvPolynomial (Fin s) F := aeval fun i ↦ C (u i)⁻¹ * X i
  have hσσ' : σ'.comp σ = AlgHom.id F _ := by
    ext i
    simp only [σ, σ', AlgHom.comp_apply, aeval_X, map_mul, aeval_C, AlgHom.id_apply,
      algebraMap_eq]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hu i), C_1, one_mul]
  have hσ'σ : σ.comp σ' = AlgHom.id F _ := by
    ext i
    simp only [σ, σ', AlgHom.comp_apply, aeval_X, map_mul, aeval_C, AlgHom.id_apply,
      algebraMap_eq]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (hu i), C_1, one_mul]
  let g := g₀.comp σ
  have hgX (i : Fin s) : g (X i) = algebraMap B L (t i) := by
    simp only [g, σ, AlgHom.comp_apply, aeval_X, map_mul]
    rw [← hta i, mul_comm]
    congr 1
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have hginj : Function.Injective g :=
    hg₀inj.comp (Function.LeftInverse.injective (g := σ') fun p ↦ congr($hσσ' p))
  have hgint : g.toRingHom.IsIntegral := by
    have : g₀ = g.comp σ' := by rw [AlgHom.comp_assoc, hσ'σ, AlgHom.comp_id]
    rw [this] at hg₀int
    exact RingHom.IsIntegral.tower_top σ'.toRingHom g.toRingHom hg₀int
  have hgaeval : g = aeval fun i ↦ algebraMap B L (t i) :=
    MvPolynomial.algHom_ext fun i ↦ by rw [hgX, aeval_X]
  -- The elements `t i` are algebraically independent over `A`.
  have hind : AlgebraicIndependent A t := by
    have h1 : AlgebraicIndependent F fun i ↦ algebraMap B L (t i) := by
      rw [algebraicIndependent_iff_injective_aeval, ← hgaeval]
      exact hginj
    exact (h1.restrictScalars (IsFractionRing.injective A F)).of_comp
      (IsScalarTower.toAlgHom A B L)
  -- Every element of `B` has a multiple by a nonzero element of `A` integral over `A[t]`.
  let φ : MvPolynomial (Fin s) A →ₐ[A] B := aeval t
  have hsq : g.toRingHom.comp (MvPolynomial.map (algebraMap A F)) =
      (algebraMap B L).comp φ.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
    · simp only [RingHom.comp_apply, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← MvPolynomial.algebraMap_eq,
        AlgHom.commutes, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    · simp [φ, hgX]
  have key (x : B) : ∃ c ∈ M, IsIntegral (Algebra.adjoin A (Set.range t)) (c • x) := by
    let : Algebra (MvPolynomial (Fin s) F) L := g.toRingHom.toAlgebra
    let : Algebra (MvPolynomial (Fin s) A) L := ((algebraMap B L).comp φ.toRingHom).toAlgebra
    let : Algebra (MvPolynomial (Fin s) A) (MvPolynomial (Fin s) F) :=
      MvPolynomial.algebraMvPolynomial
    have : IsScalarTower (MvPolynomial (Fin s) A) (MvPolynomial (Fin s) F) L :=
      IsScalarTower.of_algebraMap_eq' hsq.symm
    have hx : IsIntegral (MvPolynomial (Fin s) F) (algebraMap B L x) := hgint _
    obtain ⟨⟨_, a₁, ha₁, rfl⟩, h₁⟩ := hx.exists_multiple_integral_of_isLocalization
      (M.map (C : A →+* MvPolynomial (Fin s) A)) _
    let : Algebra (MvPolynomial (Fin s) A) B := φ.toRingHom.toAlgebra
    have : IsScalarTower (MvPolynomial (Fin s) A) B L := IsScalarTower.of_algebraMap_eq' rfl
    have hC : (algebraMap (MvPolynomial (Fin s) A) B).comp C = algebraMap A B :=
      RingHom.ext fun r ↦ by simp [RingHom.algebraMap_toAlgebra, φ]
    have : IsLocalization (Algebra.algebraMapSubmonoid B
        (M.map (C : A →+* MvPolynomial (Fin s) A))) L := by
      have e : Algebra.algebraMapSubmonoid B (M.map (C : A →+* MvPolynomial (Fin s) A)) =
          Algebra.algebraMapSubmonoid B M := by
        ext z
        simp only [Algebra.algebraMapSubmonoid, Submonoid.mem_map]
        constructor
        · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
          exact ⟨r, hr, congr($hC r).symm⟩
        · rintro ⟨r, hr, rfl⟩
          exact ⟨C r, ⟨r, hr, rfl⟩, congr($hC r)⟩
      rw [e]
      infer_instance
    have h₁' : IsIntegral (MvPolynomial (Fin s) A) (algebraMap B L (a₁ • x)) := by
      convert h₁ using 1
      rw [Submonoid.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]
      congr 1
      rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin s) A) B L]
      exact congrArg (algebraMap B L) congr($hC a₁).symm
    obtain ⟨_, ⟨a₂, ha₂, rfl⟩, h₂⟩ :=
      IsLocalization.exists_isIntegral_smul_of_isIntegral_map
        (M.map (C : A →+* MvPolynomial (Fin s) A)) h₁'
    refine ⟨a₂ * a₁, mul_mem ha₂ ha₁, ?_⟩
    have h₃ := IsIntegral.map_of_comp_eq φ.rangeRestrict.toRingHom (RingHom.id B)
      (RingHom.ext fun _ ↦ rfl) h₂
    rw [Algebra.adjoin_range_eq_range_aeval]
    convert h₃ using 1
    rw [RingHom.id_apply, Algebra.smul_def (C a₂), ← RingHom.comp_apply, hC, ← Algebra.smul_def,
      smul_smul]
  -- Clear the denominators of a finite set of generators.
  choose c hcM hc using key
  obtain ⟨G, hG⟩ := Algebra.FiniteType.out (R := A) (A := B)
  obtain ⟨f, hf⟩ : ∃ f : A, f = ∏ x ∈ G, c x := ⟨_, rfl⟩
  have hf0 : f ≠ 0 := hf ▸ Finset.prod_ne_zero_iff.mpr fun x _ ↦ nonZeroDivisors.ne_zero (hcM x)
  refine ⟨s, t, f, hf0, hind, fun x ↦ ?_⟩
  have hx : x ∈ Algebra.adjoin A (G : Set B) := hG ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    refine ⟨1, ?_⟩
    rw [pow_one, hf, ← Finset.mul_prod_erase G c hx, mul_comm, mul_smul]
    exact (hc x).smul _
  | algebraMap r =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_smul, IsScalarTower.algebraMap_apply A (Algebra.adjoin A (Set.range t)) B]
    exact isIntegral_algebraMap
  | add x y _ _ hx hy =>
    obtain ⟨m₁, hm₁⟩ := hx
    obtain ⟨m₂, hm₂⟩ := hy
    refine ⟨m₁ + m₂, ?_⟩
    have e₁ : f ^ (m₁ + m₂) • x = f ^ m₂ • (f ^ m₁ • x) := by rw [pow_add, mul_comm, mul_smul]
    have e₂ : f ^ (m₁ + m₂) • y = f ^ m₁ • (f ^ m₂ • y) := by rw [pow_add, mul_smul]
    rw [smul_add, e₁, e₂]
    exact (hm₁.smul _).add (hm₂.smul _)
  | mul x y _ _ hx hy =>
    obtain ⟨m₁, hm₁⟩ := hx
    obtain ⟨m₂, hm₂⟩ := hy
    refine ⟨m₁ + m₂, ?_⟩
    rw [pow_add, ← smul_mul_smul_comm]
    exact hm₁.mul hm₂

end SectionConjecture.Standard
