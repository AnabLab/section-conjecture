import SectionConjecture.Standard.SIdeles
import SectionConjecture.Standard.SFieldPadicDivisible
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Unramified.Field

/-!
# Divisibility of the `S`-idèles

Let `K` be a number field, `K̄` an algebraic closure, `S` a finite set of rational primes and
`J_S = ∏_{p ∈ S} (K_S ⊗_ℚ ℚ_p)^× × (K_S ⊗_ℚ ℝ)^×` (`idelesS`), realized as the elements of
`IdeleCoeff K̄ S` fixed by `ramKernel`. This file shows that `J_S` is `q`-divisible for every odd
prime `q ∈ S` (`exists_nsmul_eq_of_idelesS_prime`) and for `q = 2` if `2 ∈ S`
(`exists_nsmul_eq_of_idelesS_of_mem`), component by component:
* at the archimedean component, for any set `H` of elements of `Gal(K̄/K)`, every element of
  `(K̄ ⊗_ℚ ℝ)^H` is an `n`-th power of an element of `(K̄ ⊗_ℚ ℝ)^H` for odd `n`
  (`exists_pow_eq_tensor_real_of_fixed`): such an element comes from `F ⊗_ℚ ℝ` for a number field
  `F ⊆ K̄^H`, and `F ⊗_ℚ ℝ` is a finite product of copies of `ℝ` and `ℂ`. The same holds for every
  `n ≠ 0` if `H` fixes a square root of `-1`
  (`exists_pow_eq_tensor_real_of_fixed_of_sq_eq_neg_one`);
* at the components above `p ∈ S`, the units of `K_S ⊗_ℚ ℚ_p` are `q`-th powers of elements of
  `K_S ⊗_ℚ ℚ_p` for every prime `q ∈ S` (`exists_pow_eq_tensor_padic_of_fixed`). Such a unit comes
  from `ℚ_p ⊗_ℚ F` for a finite extension `F ⊆ K_S` of `K`
  (`exists_intermediateField_of_tensor_fixed`), a finite product of completions of `F` above `p`.
  Each of them lies in the local field `(K_S)_𝔭 = ℚ_p(ι(K_S)) ⊆ ℚ̄_p` of a place `𝔭` of `K_S`,
  whose multiplicative group is `q`-divisible (`exists_pow_eq_of_mem_adjoin_padic`, a standard
  result of Neukirch–Schmidt–Wingberg, in `Standard/SFieldPadicDivisible.lean`); the roots live
  at a finite level, and after passing to a normal closure inside `K_S` they glue to a root in
  `ℚ_p ⊗_ℚ F'` (`exists_pow_eq_tensor_padic_of_le_fixedField`).
-/

namespace SectionConjecture.Standard

open PartI TauCeti
open scoped TensorProduct

section Real

/-- Every real number has an `n`-th root for odd `n`. -/
theorem exists_real_pow_eq_of_odd {n : ℕ} (hn : Odd n) (r : ℝ) : ∃ s : ℝ, s ^ n = r := by
  rcases le_or_gt 0 r with hr | hr
  · exact ⟨r ^ (n⁻¹ : ℝ), Real.rpow_inv_natCast_pow hr hn.pos.ne'⟩
  · refine ⟨-((-r) ^ (n⁻¹ : ℝ)), ?_⟩
    rw [hn.neg_pow, Real.rpow_inv_natCast_pow (neg_nonneg.mpr hr.le) hn.pos.ne', neg_neg]

/-- In a finite extension of `ℝ`, every element has an `n`-th root for odd `n`: the extension is
`ℝ` or `ℂ`. -/
theorem exists_pow_eq_of_finiteDimensional_real (L : Type*) [Field L] [Algebra ℝ L]
    [FiniteDimensional ℝ L] {n : ℕ} (hn : Odd n) (a : L) : ∃ b : L, b ^ n = a := by
  let φ : L →ₐ[ℝ] ℂ := IsAlgClosed.lift
  have hprime : (Module.finrank ℝ ℂ).Prime := by
    rw [Complex.finrank_real_complex]
    exact Nat.prime_two
  rcases (IntermediateField.isSimpleOrder_of_finrank_prime ℝ ℂ hprime).eq_bot_or_eq_top
    φ.fieldRange with h | h
  · have ha : φ a ∈ φ.fieldRange := ⟨a, rfl⟩
    rw [h, IntermediateField.mem_bot] at ha
    obtain ⟨r, hr⟩ := ha
    obtain ⟨s, hs⟩ := exists_real_pow_eq_of_odd hn r
    refine ⟨algebraMap ℝ L s, φ.injective ?_⟩
    change φ (algebraMap ℝ L s ^ n) = φ a
    rw [map_pow, AlgHom.commutes, ← hr, ← hs, map_pow]
  · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (φ a) hn.pos
    have hc' : c ∈ φ.fieldRange := h ▸ IntermediateField.mem_top
    obtain ⟨b, rfl⟩ := hc'
    exact ⟨b, φ.injective (by change φ (b ^ n) = φ a; rw [map_pow]; exact hc)⟩

/-- For a number field `F`, every element of `F ⊗_ℚ ℝ` has an `n`-th root for odd `n`: the ring
is reduced and finite-dimensional over `ℝ`, hence a finite product of finite extensions of `ℝ`. -/
theorem exists_pow_eq_tensor_real (F : Type*) [Field F] [CharZero F] [FiniteDimensional ℚ F]
    {n : ℕ} (hn : Odd n) (w : F ⊗[ℚ] ℝ) : ∃ v : F ⊗[ℚ] ℝ, v ^ n = w := by
  let A := ℝ ⊗[ℚ] F
  have : Algebra.FormallyUnramified ℚ F := Algebra.FormallyUnramified.of_isSeparable ℚ F
  have : IsReduced A := Algebra.FormallyUnramified.isReduced_of_field ℝ A
  have : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
  suffices h : ∀ a : A, ∃ b : A, b ^ n = a by
    obtain ⟨b, hb⟩ := h (Algebra.TensorProduct.comm ℚ F ℝ w)
    refine ⟨(Algebra.TensorProduct.comm ℚ F ℝ).symm b, ?_⟩
    rw [← map_pow, hb, AlgEquiv.symm_apply_apply]
  intro a
  have hI (I : MaximalSpectrum A) : ∃ b : A ⧸ I.asIdeal, b ^ n = Ideal.Quotient.mk _ a := by
    let := Ideal.Quotient.field I.asIdeal
    have : FiniteDimensional ℝ (A ⧸ I.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℝ I.asIdeal).toLinearMap
        Ideal.Quotient.mk_surjective
    exact exists_pow_eq_of_finiteDimensional_real _ hn _
  choose b hb using hI
  refine ⟨(IsArtinianRing.equivPi A).symm b, (IsArtinianRing.equivPi A).injective ?_⟩
  rw [map_pow, AlgEquiv.apply_symm_apply]
  funext I
  rw [Pi.pow_apply, hb, IsArtinianRing.equivPi_apply]

variable {K : Type} [Field K] {Kb : Type} [Field Kb] [Algebra K Kb] [CharZero Kb]

/-- An element of `K̄ ⊗_ℚ ℝ` fixed by a set `H` of automorphisms of `K̄` comes from `F ⊗_ℚ ℝ`, for
a subfield `F` of `K̄` finite over `ℚ` and fixed pointwise by `H`: write it as `∑ cᵢ ⊗ bᵢ` in a
`ℚ`-basis `(bᵢ)` of `ℝ`, then each `cᵢ` is fixed by `H`. -/
theorem exists_intermediateField_of_tensor_real_fixed [Algebra.IsAlgebraic ℚ Kb]
    (H : Set Gal(Kb/K)) (u : Kb ⊗[ℚ] ℝ) (hu : ∀ σ ∈ H, tensorGal K ℝ σ u = u) :
    ∃ F : IntermediateField ℚ Kb, FiniteDimensional ℚ F ∧ (∀ σ ∈ H, ∀ x ∈ F, σ x = x) ∧
      ∃ w : F ⊗[ℚ] ℝ, Algebra.TensorProduct.map F.val (AlgHom.id ℚ ℝ) w = u := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let e := TensorProduct.equivFinsuppOfBasisRight (M := Kb) b
  have he (σ : Gal(Kb/K)) (t : Kb ⊗[ℚ] ℝ) (i) : e (tensorGal K ℝ σ t) i = σ (e t i) := by
    induction t using TensorProduct.inductionOn with
    | tmul a r =>
      rw [tensorGal_tmul, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_rat_smul]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  have hfix (σ) (hσ : σ ∈ H) (i) : σ (e u i) = e u i := by
    rw [← he, hu σ hσ]
  let s : Set Kb := ↑((e u).support.image (e u))
  refine ⟨IntermediateField.adjoin ℚ s, IntermediateField.finiteDimensional_adjoin
    fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic x).isIntegral, fun σ hσ x hx ↦ ?_, ?_⟩
  · let φ : IntermediateField.adjoin ℚ s →ₐ[ℚ] Kb :=
      ((σ : Kb ≃+* Kb).toRingHom.toRatAlgHom).comp (IntermediateField.adjoin ℚ s).val
    have : φ = (IntermediateField.adjoin ℚ s).val := by
      refine IntermediateField.adjoin_algHom_ext ℚ fun y hy ↦ ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact hfix σ hσ i
    exact congrArg (fun f ↦ f ⟨x, hx⟩) this
  · refine ⟨∑ i ∈ (e u).support.attach,
      (⟨e u i, IntermediateField.subset_adjoin _ _
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ i.2))⟩ :
          IntermediateField.adjoin ℚ s) ⊗ₜ b i, ?_⟩
    rw [map_sum]
    simp only [Algebra.TensorProduct.map_tmul, IntermediateField.val_mk, AlgHom.id_apply]
    rw [Finset.sum_attach (e u).support (fun i ↦ e u i ⊗ₜ[ℚ] b i)]
    conv_rhs => rw [← e.symm_apply_apply u]
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum]

/-- For a set `H` of automorphisms of `K̄`, every element of `K̄ ⊗_ℚ ℝ` fixed by `H` is the `n`-th
power of an element fixed by `H`, for odd `n`. -/
theorem exists_pow_eq_tensor_real_of_fixed [Algebra.IsAlgebraic ℚ Kb] (H : Set Gal(Kb/K))
    {n : ℕ} (hn : Odd n) (u : Kb ⊗[ℚ] ℝ) (hu : ∀ σ ∈ H, tensorGal K ℝ σ u = u) :
    ∃ v : Kb ⊗[ℚ] ℝ, (∀ σ ∈ H, tensorGal K ℝ σ v = v) ∧ v ^ n = u := by
  obtain ⟨F, hF, hFH, w, rfl⟩ := exists_intermediateField_of_tensor_real_fixed H u hu
  obtain ⟨v, rfl⟩ := exists_pow_eq_tensor_real F hn w
  refine ⟨Algebra.TensorProduct.map F.val (AlgHom.id ℚ ℝ) v, fun σ hσ ↦ ?_,
    (map_pow _ _ _).symm⟩
  clear hu
  induction v using TensorProduct.inductionOn with
  | tmul a r =>
    rw [Algebra.TensorProduct.map_tmul, tensorGal_tmul]
    exact congrArg (· ⊗ₜ[ℚ] _) (hFH σ hσ a a.2)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- If `F` contains a square root of `-1`, every element of `F ⊗_ℚ ℝ` has an `n`-th root for every
`n ≠ 0`: the ring is a finite product of copies of `ℂ`. -/
theorem exists_pow_eq_tensor_real_of_sq_eq_neg_one (F : Type*) [Field F] [CharZero F]
    [FiniteDimensional ℚ F] {i : F} (hi : i ^ 2 = -1) {n : ℕ} (hn : n ≠ 0) (w : F ⊗[ℚ] ℝ) :
    ∃ v : F ⊗[ℚ] ℝ, v ^ n = w := by
  let A := ℝ ⊗[ℚ] F
  have : Algebra.FormallyUnramified ℚ F := Algebra.FormallyUnramified.of_isSeparable ℚ F
  have : IsReduced A := Algebra.FormallyUnramified.isReduced_of_field ℝ A
  have : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
  suffices h : ∀ a : A, ∃ b : A, b ^ n = a by
    obtain ⟨b, hb⟩ := h (Algebra.TensorProduct.comm ℚ F ℝ w)
    refine ⟨(Algebra.TensorProduct.comm ℚ F ℝ).symm b, ?_⟩
    rw [← map_pow, hb, AlgEquiv.symm_apply_apply]
  intro a
  have hI (I : MaximalSpectrum A) : ∃ b : A ⧸ I.asIdeal, b ^ n = Ideal.Quotient.mk _ a := by
    let := Ideal.Quotient.field I.asIdeal
    have : FiniteDimensional ℝ (A ⧸ I.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℝ I.asIdeal).toLinearMap
        Ideal.Quotient.mk_surjective
    let φ : A ⧸ I.asIdeal →ₐ[ℝ] ℂ := IsAlgClosed.lift
    let j : A ⧸ I.asIdeal := Ideal.Quotient.mk _ (1 ⊗ₜ[ℚ] i)
    have hj : φ j ^ 2 = -1 := by
      have h1 : (1 ⊗ₜ[ℚ] i : A) ^ 2 = -1 := by
        rw [Algebra.TensorProduct.tmul_pow, hi, one_pow, TensorProduct.tmul_neg]
        rfl
      rw [← map_pow, ← map_pow, h1, map_neg, map_neg, map_one, map_one]
    have hI : Complex.I ∈ φ.range := by
      have h2 : (φ j - Complex.I) * (φ j + Complex.I) = 0 := by
        linear_combination hj - Complex.I_sq
      rcases mul_eq_zero.1 h2 with h | h
      · exact ⟨j, sub_eq_zero.1 h⟩
      · exact ⟨-j, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right h⟩
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (φ (Ideal.Quotient.mk _ a))
      (Nat.pos_of_ne_zero hn)
    have hcr : c ∈ φ.range := by
      rw [← Complex.re_add_im c]
      exact add_mem (φ.range.algebraMap_mem c.re) (mul_mem (φ.range.algebraMap_mem c.im) hI)
    obtain ⟨b, rfl⟩ := hcr
    exact ⟨b, φ.injective ((map_pow φ b n).trans hc)⟩
  choose b hb using hI
  refine ⟨(IsArtinianRing.equivPi A).symm b, (IsArtinianRing.equivPi A).injective ?_⟩
  rw [map_pow, AlgEquiv.apply_symm_apply]
  funext I
  rw [Pi.pow_apply, hb, IsArtinianRing.equivPi_apply]

/-- For a set `H` of automorphisms of `K̄` fixing a square root of `-1`, every element of
`K̄ ⊗_ℚ ℝ` fixed by `H` is the `n`-th power of an element fixed by `H`, for every `n ≠ 0`. -/
theorem exists_pow_eq_tensor_real_of_fixed_of_sq_eq_neg_one [Algebra.IsAlgebraic ℚ Kb]
    (H : Set Gal(Kb/K)) {i : Kb} (hi : i ^ 2 = -1) (hiH : ∀ σ ∈ H, σ i = i)
    {n : ℕ} (hn : n ≠ 0) (u : Kb ⊗[ℚ] ℝ) (hu : ∀ σ ∈ H, tensorGal K ℝ σ u = u) :
    ∃ v : Kb ⊗[ℚ] ℝ, (∀ σ ∈ H, tensorGal K ℝ σ v = v) ∧ v ^ n = u := by
  obtain ⟨F, hF, hFH, w, rfl⟩ := exists_intermediateField_of_tensor_real_fixed H u hu
  have hfi : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {i}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral i)
  let F' := F ⊔ IntermediateField.adjoin ℚ {i}
  have hF'H : ∀ σ ∈ H, ∀ x ∈ F', σ x = x := by
    intro σ hσ
    let σ' : Gal(Kb/ℚ) := AlgEquiv.ofRingEquiv (f := (σ : Kb ≃+* Kb)) fun r ↦ map_ratCast σ r
    let N : IntermediateField ℚ Kb := IntermediateField.fixedField (Subgroup.zpowers σ')
    have hN {x : Kb} (hx : σ x = x) : x ∈ N := by
      rw [IntermediateField.mem_fixedField_iff]
      exact fun f hf ↦ (Subgroup.zpowers_le (H := MulAction.stabilizer Gal(Kb/ℚ) x)
        (g := σ')).2 hx hf
    have h : F' ≤ N := sup_le (fun x hx ↦ hN (hFH σ hσ x hx))
      (IntermediateField.adjoin_simple_le_iff.2 (hN (hiH σ hσ)))
    exact fun x hx ↦ (IntermediateField.mem_fixedField_iff _ _).1 (h hx) _
      (Subgroup.mem_zpowers _)
  let i' : F' := ⟨i, le_sup_right (a := F) (IntermediateField.mem_adjoin_simple_self ℚ i)⟩
  let ψ : F →ₐ[ℚ] F' := IntermediateField.inclusion le_sup_left
  obtain ⟨v, hv⟩ := exists_pow_eq_tensor_real_of_sq_eq_neg_one F' (i := i') (Subtype.ext hi) hn
    (Algebra.TensorProduct.map ψ (AlgHom.id ℚ ℝ) w)
  refine ⟨Algebra.TensorProduct.map F'.val (AlgHom.id ℚ ℝ) v, fun σ hσ ↦ ?_, ?_⟩
  · clear hu hv
    induction v using TensorProduct.inductionOn with
    | tmul a r =>
      rw [Algebra.TensorProduct.map_tmul, tensorGal_tmul]
      exact congrArg (· ⊗ₜ[ℚ] _) (hF'H σ hσ a a.2)
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · rw [← map_pow, hv, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
    rfl

end Real

section Nsmul

/-- An additive monoid that is `q`-divisible for every prime `q ∣ n` is `n`-divisible. -/
theorem exists_nsmul_eq_of_forall_prime {A : Type*} [AddMonoid A] {n : ℕ} (hn : n ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → ∀ x : A, ∃ y : A, q • y = x) (x : A) :
    ∃ y : A, n • y = x := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  rcases eq_or_ne n 1 with rfl | h1
  · exact ⟨x, one_nsmul x⟩
  have hq := Nat.minFac_prime h1
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hn (by rw [hm, mul_zero])
  have hmn : m < n := by
    have := hq.two_le
    have := Nat.pos_of_ne_zero hm0
    rw [hm]
    nlinarith
  obtain ⟨y, rfl⟩ := ih m hmn hm0
    (fun q hq hqm ↦ h q hq (hqm.trans (Dvd.intro_left _ hm.symm))) x
  obtain ⟨z, rfl⟩ := h _ hq (Nat.minFac_dvd n) y
  exact ⟨z, by rw [← mul_nsmul']; exact congrArg (· • z) (hm.trans (mul_comm _ _))⟩

end Nsmul

section Padic

/-- Fields of characteristic zero form a tower over `ℚ`. -/
local instance isScalarTower_rat_of_charZero (A B : Type*) [Field A] [CharZero A] [Field B]
    [CharZero B] [Algebra A B] : IsScalarTower ℚ A B :=
  IsScalarTower.of_algebraMap_eq fun x => (map_ratCast (algebraMap A B) x).symm

variable {K : Type} [Field K] {Kb : Type} [Field Kb] [Algebra K Kb] [CharZero Kb]

/-- In a reduced finite `ℚ_p`-algebra `B`, an element `b` whose image under every `ℚ_p`-algebra
map `ψ : B → ℚ̄_p` is the `n`-th power of an element of `ψ(B)` is an `n`-th power: `B` is a
finite product of finite extensions of `ℚ_p`, each of which embeds into `ℚ̄_p`. -/
theorem exists_pow_eq_of_forall_algHom_padic {p : ℕ} [Fact p.Prime] (B : Type*) [CommRing B]
    [Algebra ℚ_[p] B] [Module.Finite ℚ_[p] B] [IsReduced B] (n : ℕ) (b : B)
    (h : ∀ ψ : B →ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p], ∃ c : B, ψ c ^ n = ψ b) :
    ∃ z : B, z ^ n = b := by
  have : IsArtinianRing B := IsArtinianRing.of_finite ℚ_[p] B
  have hI (I : MaximalSpectrum B) : ∃ c : B ⧸ I.asIdeal, c ^ n = Ideal.Quotient.mk _ b := by
    let := Ideal.Quotient.field I.asIdeal
    have : FiniteDimensional ℚ_[p] (B ⧸ I.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℚ_[p] I.asIdeal).toLinearMap
        Ideal.Quotient.mk_surjective
    have : Module.Free ℚ_[p] (B ⧸ I.asIdeal) := Module.Free.of_divisionRing _ _
    have : Module.Free ℚ_[p] (AlgebraicClosure ℚ_[p]) := Module.Free.of_divisionRing _ _
    have : Module.IsTorsionFree ℚ_[p] (B ⧸ I.asIdeal) := Module.Free.instIsTorsionFree _ _
    have : Module.IsTorsionFree ℚ_[p] (AlgebraicClosure ℚ_[p]) := Module.Free.instIsTorsionFree _ _
    let φ : B ⧸ I.asIdeal →ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p] := IsAlgClosed.lift
    obtain ⟨c, hc⟩ := h (φ.comp (Ideal.Quotient.mkₐ ℚ_[p] I.asIdeal))
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at hc
    exact ⟨Ideal.Quotient.mk _ c, φ.injective (by rw [map_pow]; exact hc)⟩
  choose c hc using hI
  refine ⟨(IsArtinianRing.equivPi B).symm c, (IsArtinianRing.equivPi B).injective ?_⟩
  rw [map_pow, AlgEquiv.apply_symm_apply]
  funext I
  rw [Pi.pow_apply, hc, IsArtinianRing.equivPi_apply]

/-- The image of `ℚ_p ⊗_ℚ E` under a `ℚ_p`-algebra map `ψ` lies in the field generated over `ℚ_p`
by the image of `E`. -/
theorem algHom_tensor_mem_adjoin_padic {p : ℕ} [Fact p.Prime] (E : Type*) [Field E]
    [Algebra ℚ E] (ψ : ℚ_[p] ⊗[ℚ] E →ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) (z : ℚ_[p] ⊗[ℚ] E) :
    ψ z ∈ IntermediateField.adjoin ℚ_[p] (Set.range fun x : E ↦ ψ (1 ⊗ₜ x)) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    have : (a ⊗ₜ[ℚ] x : ℚ_[p] ⊗[ℚ] E) = a • (1 ⊗ₜ x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this, map_smul]
    exact IntermediateField.smul_mem _ (IntermediateField.subset_adjoin _ _ (Set.mem_range_self x))
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- A `ℚ`-embedding of an intermediate field `F` of `K̄/K` into an algebraically closed field
extends to `K̄`. -/
theorem exists_algHom_extend_of_intermediateField [Algebra.IsAlgebraic K Kb]
    (F : IntermediateField K Kb) {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    (κ : F →ₐ[ℚ] Ω) : ∃ ι : Kb →ₐ[ℚ] Ω, ∀ x : F, ι x = κ x := by
  let : Algebra F Ω := κ.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic F Kb := Algebra.IsAlgebraic.tower_top (K := K) F
  let ι0 : Kb →ₐ[F] Ω := IsAlgClosed.lift
  exact ⟨(ι0 : Kb →+* Ω).toRatAlgHom, fun x ↦ ι0.commutes x⟩

/-- Two `ℚ`-embeddings `ι, ι'` of `K̄` into a field that agree on an intermediate field `F` of
`K̄/K` differ by a `K`-endomorphism `g` of `K̄`: `ι' ∘ g = ι`. Both have image the algebraic
closure of `ℚ` in the target. -/
theorem exists_algHom_comp_eq_of_eqOn [Algebra.IsAlgebraic ℚ Kb] [IsAlgClosed Kb]
    {Ω : Type} [Field Ω] [CharZero Ω] (F : IntermediateField K Kb) (ι ι' : Kb →ₐ[ℚ] Ω)
    (h : ∀ x ∈ F, ι x = ι' x) : ∃ g : Kb →ₐ[K] Kb, ∀ x, ι' (g x) = ι x := by
  let e : Kb ≃ₐ[ℚ] ι'.fieldRange := AlgEquiv.ofInjectiveField ι'
  have : IsAlgClosed ι'.fieldRange := IsAlgClosed.of_ringEquiv Kb _ e.toRingEquiv
  let f : Kb →ₐ[ℚ] ι'.fieldRange :=
    (IntermediateField.algHomEquivAlgHomOfSplits Ω ι'.fieldRange
      (fun _ ↦ IsAlgClosed.splits _)).symm ι
  have hf (x : Kb) : (f x : Ω) = ι x :=
    IntermediateField.algHomEquivAlgHomOfSplits_apply_apply Ω ι'.fieldRange
      (fun _ ↦ IsAlgClosed.splits _) f x
  let g0 : Kb →ₐ[ℚ] Kb := e.symm.toAlgHom.comp f
  have hg0 (x : Kb) : ι' (g0 x) = ι x := by
    rw [← hf]
    exact congrArg Subtype.val (e.apply_symm_apply (f x))
  refine ⟨{ g0 with commutes' := fun k ↦ ι'.injective ?_ }, hg0⟩
  change ι' (g0 _) = _
  rw [hg0, h _ (IntermediateField.algebraMap_mem F k)]
  rfl

variable [NumberField K] [IsAlgClosure K Kb]

/-- The finite-level form of `exists_pow_eq_tensor_padic_of_fixed`. Let `F ⊆ K_S` be a finite
extension of `K` and `w ∈ ℚ_p ⊗_ℚ F` an element whose image under every `ℚ_p`-algebra map to
`ℚ̄_p` is nonzero (a unit of `ℚ_p ⊗_ℚ F = ∏_{v ∣ p} F_v`). Then `w` becomes a `q`-th power in
`ℚ_p ⊗_ℚ F'` for a finite extension `F ⊆ F' ⊆ K_S` of `K`.

Each image of `w` lies in a completion `ℚ_p(ι(F)) ⊆ (K_S)_𝔭 = ℚ_p(ι(K_S))`, where it has a `q`-th
root (`exists_pow_eq_of_mem_adjoin_padic`), which already lies in `ℚ_p(ι(L))` for a finite
`L ⊆ K_S`. Let `F'` be the normal closure over `K` of `F` and these `L`; it lies in `K_S`, which is
normal over `K`. Every embedding of `F'` into `ℚ̄_p` is conjugate over `F` to one of the chosen
`ι`, so the roots lie in all the factors `ℚ_p(κ(F'))` of the reduced ring `ℚ_p ⊗_ℚ F'`. -/
theorem exists_pow_eq_tensor_padic_of_le_fixedField (S : Set ℕ) (p : ℕ) [Fact p.Prime]
    (hp : p ∈ S) {q : ℕ} (hq : q.Prime) (hqS : q ∈ S) (F : IntermediateField K Kb)
    [FiniteDimensional K F] (hF : F ≤ IntermediateField.fixedField (ramKernel K Kb S))
    (w : ℚ_[p] ⊗[ℚ] F) (hw : ∀ ψ : ℚ_[p] ⊗[ℚ] F →ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p], ψ w ≠ 0) :
    ∃ (F' : IntermediateField K Kb) (h : F ≤ F'), FiniteDimensional K F' ∧
      F' ≤ IntermediateField.fixedField (ramKernel K Kb S) ∧
      ∃ z : ℚ_[p] ⊗[ℚ] F', z ^ q = Algebra.TensorProduct.map (AlgHom.id ℚ_[p] ℚ_[p])
        (IntermediateField.inclusion h : F →+* F').toRatAlgHom w := by
  classical
  set KS := IntermediateField.fixedField (ramKernel K Kb S)
  have : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ Kb := Algebra.IsAlgebraic.trans ℚ K Kb
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  have : FiniteDimensional ℚ F := Module.Finite.trans K F
  let ψ (κ : F →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
      ℚ_[p] ⊗[ℚ] F →ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p] :=
    Algebra.TensorProduct.lift (Algebra.ofId ℚ_[p] _) κ fun _ _ ↦ Commute.all _ _
  have hψ (κ : F →ₐ[ℚ] AlgebraicClosure ℚ_[p]) (x : F) : ψ κ (1 ⊗ₜ x) = κ x := by
    simp [ψ]
  choose ι hι using fun κ : F →ₐ[ℚ] AlgebraicClosure ℚ_[p] ↦
    exists_algHom_extend_of_intermediateField F κ
  have hloc (κ : F →ₐ[ℚ] AlgebraicClosure ℚ_[p]) :
      ∃ y ∈ IntermediateField.adjoin ℚ_[p] (ι κ '' KS), y ^ q = ψ κ w := by
    refine exists_pow_eq_of_mem_adjoin_padic K Kb S p hp hq hqS (ι κ) ?_ (hw _)
    refine IntermediateField.adjoin_le_iff.mpr ?_ (algHom_tensor_mem_adjoin_padic F (ψ κ) w)
    rintro _ ⟨x, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨x, hF x.2, by rw [hι]; exact (hψ κ x).symm⟩
  choose y hy hyq using hloc
  choose T hTsub hyT using fun κ ↦ IntermediateField.exists_finset_of_mem_adjoin (hy κ)
  let U : Set Kb := ⋃ κ, (ι κ) ⁻¹' (T κ : Set (AlgebraicClosure ℚ_[p])) ∩ KS
  have hUfin : U.Finite := Set.finite_iUnion fun κ ↦
    ((T κ).finite_toSet.preimage (ι κ).injective.injOn).inter_of_left _
  have hUKS : U ⊆ KS := Set.iUnion_subset fun κ ↦ Set.inter_subset_right
  have hTU (κ) : (T κ : Set (AlgebraicClosure ℚ_[p])) ⊆ ι κ '' U := by
    intro ω hω
    obtain ⟨x, hx, rfl⟩ := hTsub κ hω
    exact ⟨x, Set.mem_iUnion.mpr ⟨κ, hω, hx⟩, rfl⟩
  have : Finite U := hUfin.to_subtype
  have : FiniteDimensional K (IntermediateField.adjoin K U) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let F0 := F ⊔ IntermediateField.adjoin K U
  let F' := IntermediateField.normalClosure K F0 Kb
  have hFF' : F ≤ F' := le_sup_left.trans (IntermediateField.le_normalClosure F0)
  have hF0 : F0 ≤ KS := sup_le hF (IntermediateField.adjoin_le_iff.mpr hUKS)
  have hF'KS : F' ≤ KS := by
    refine normalClosure_le_iff.mpr fun f ↦ ?_
    rintro _ ⟨x, rfl⟩
    have hgx : f.liftNormal Kb x = f x := f.liftNormal_commutes Kb x
    let τ : Gal(Kb/K) :=
      AlgEquiv.ofBijective (f.liftNormal Kb) (Algebra.IsAlgebraic.algHom_bijective _)
    have hx : (x : Kb) ∈ KS := hF0 x.2
    rw [IntermediateField.mem_fixedField_iff] at hx ⊢
    intro σ hσ
    have hconj : τ⁻¹ * σ * τ ∈ ramKernel K Kb S := by
      simpa only [inv_inv] using
        (inferInstance : (ramKernel K Kb S).Normal).conj_mem σ hσ τ⁻¹
    have h1 := hx _ hconj
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h1
    have h2 : σ (τ x) = τ x := by simpa using congrArg τ h1
    change σ (f x) = f x
    rw [← hgx]
    exact h2
  refine ⟨F', hFF', inferInstance, hF'KS, ?_⟩
  have : FiniteDimensional ℚ F' := Module.Finite.trans K F'
  have : Algebra.FormallyUnramified ℚ F' := Algebra.FormallyUnramified.of_isSeparable ℚ F'
  have : IsReduced (ℚ_[p] ⊗[ℚ] F') :=
    Algebra.FormallyUnramified.isReduced_of_field ℚ_[p] (ℚ_[p] ⊗[ℚ] F')
  refine exists_pow_eq_of_forall_algHom_padic (p := p) (ℚ_[p] ⊗[ℚ] F') q _ fun ψ' ↦ ?_
  let κ' : F' →ₐ[ℚ] AlgebraicClosure ℚ_[p] :=
    (ψ'.restrictScalars ℚ).comp Algebra.TensorProduct.includeRight
  let κ0 : F →ₐ[ℚ] AlgebraicClosure ℚ_[p] :=
    κ'.comp (IntermediateField.inclusion hFF' : F →+* F').toRatAlgHom
  have hcomp : ψ' (Algebra.TensorProduct.map (AlgHom.id ℚ_[p] ℚ_[p])
      (IntermediateField.inclusion hFF' : F →+* F').toRatAlgHom w) = ψ κ0 w := by
    rw [← AlgHom.comp_apply]
    congr 1
    refine Algebra.TensorProduct.ext' fun a x ↦ ?_
    simp [ψ, κ0, κ', Algebra.TensorProduct.lift_tmul]
    rw [← Algebra.smul_def, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  obtain ⟨ι', hι'⟩ := exists_algHom_extend_of_intermediateField F' κ'
  obtain ⟨g, hg⟩ := exists_algHom_comp_eq_of_eqOn F (ι κ0) ι' fun x hx ↦ by
    rw [hι κ0 ⟨x, hx⟩, hι' ⟨x, hFF' hx⟩]
    rfl
  have hrange : (T κ0 : Set (AlgebraicClosure ℚ_[p])) ⊆ ψ'.range := by
    intro ω hω
    obtain ⟨u, hu, rfl⟩ := hTU κ0 hω
    have hgu : g u ∈ F' := (g.comp F0.val).fieldRange_le_normalClosure
      ⟨⟨u, le_sup_right (a := F) (IntermediateField.subset_adjoin K U hu)⟩, rfl⟩
    exact ⟨1 ⊗ₜ ⟨g u, hgu⟩, (hι' ⟨g u, hgu⟩).symm.trans (hg u)⟩
  have hymem : y κ0 ∈ ψ'.range := by
    have := hyT κ0
    rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_toSubalgebra] at this
    exact Algebra.adjoin_le hrange this
  obtain ⟨c, hc⟩ := hymem
  exact ⟨c, by rw [show ψ' c = y κ0 from hc, hyq, hcomp]⟩
end Padic

section Ideles

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

/-- Let `p` and `q` be primes in a set `S` of rational primes, and `K_S` the maximal extension of
`K` inside `K̄` unramified outside `S` and the archimedean places (the fixed field of
`ramKernel`). Every unit of `K_S ⊗_ℚ ℚ_p = (K̄ ⊗_ℚ ℚ_p)^{ramKernel}` is the `q`-th power of an
element of `K_S ⊗_ℚ ℚ_p`.

J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
Corollary 10.11.6, p. 708, and its proof, p. 710: for `S ⊇ S_q ∪ S_∞`, the multiplicative group
of `(k_S)_𝔭` (the union of the completions of the finite subextensions) is `q`-divisible for every
`𝔭 ∈ S(k_S)`, and `k_S ⊗_ℚ ℚ_p = lim_L ∏_{w ∣ p} L_w`. The unit comes from `F ⊗_ℚ ℚ_p` for a
finite extension `F ⊆ K_S` of `K` (`exists_intermediateField_of_tensor_fixed`); its images under
the embeddings `ℚ_p ⊗_ℚ F → ℚ̄_p` are nonzero, and the finite-level statement
`exists_pow_eq_tensor_padic_of_le_fixedField` gives the root. -/
theorem exists_pow_eq_tensor_padic_of_fixed (S : Set ℕ) (p : ℕ) [Fact p.Prime] (hp : p ∈ S)
    {q : ℕ} (hq : q.Prime) (hqS : q ∈ S) (t : Kb ⊗[ℚ] ℚ_[p]) (ht : IsUnit t)
    (hfix : ∀ σ ∈ ramKernel K Kb S, tensorGal K ℚ_[p] σ t = t) :
    ∃ v : Kb ⊗[ℚ] ℚ_[p], (∀ σ ∈ ramKernel K Kb S, tensorGal K ℚ_[p] σ v = v) ∧ v ^ q = t := by
  have : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic
  obtain ⟨F, hFfin, hFfix, w0, rfl⟩ := exists_intermediateField_of_tensor_fixed
    (ramKernel K Kb S : Set Gal(Kb/K)) ℚ_[p] t hfix
  have hF : F ≤ IntermediateField.fixedField (ramKernel K Kb S) := fun x hx ↦
    (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ ↦ hFfix σ hσ x hx
  let w : ℚ_[p] ⊗[ℚ] F := Algebra.TensorProduct.comm ℚ F ℚ_[p] w0
  have hw (ψ : ℚ_[p] ⊗[ℚ] F →ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p]) : ψ w ≠ 0 := by
    obtain ⟨ι, hι⟩ := exists_algHom_extend_of_intermediateField F
      ((ψ.restrictScalars ℚ).comp Algebra.TensorProduct.includeRight)
    let Ψ : Kb ⊗[ℚ] ℚ_[p] →ₐ[ℚ] AlgebraicClosure ℚ_[p] :=
      Algebra.TensorProduct.lift ι ((Algebra.ofId ℚ_[p] _).restrictScalars ℚ)
        fun _ _ ↦ Commute.all _ _
    have hΨ (w1 : F ⊗[ℚ] ℚ_[p]) : Ψ (Algebra.TensorProduct.map (F.val : F →+* Kb).toRatAlgHom
        (AlgHom.id ℚ ℚ_[p]) w1) = ψ (Algebra.TensorProduct.comm ℚ F ℚ_[p] w1) := by
      induction w1 using TensorProduct.inductionOn with
      | tmul x a =>
        simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul, Ψ,
          Algebra.TensorProduct.lift_tmul, AlgHom.id_apply]
        change ι (x : Kb) * algebraMap ℚ_[p] _ a = _
        rw [hι, mul_comm, ← Algebra.smul_def]
        change a • ψ (1 ⊗ₜ x) = _
        rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    rw [← hΨ]
    exact (ht.map Ψ).ne_zero
  obtain ⟨F', hFF', hF'fin, hF'KS, z, hz⟩ :=
    exists_pow_eq_tensor_padic_of_le_fixedField S p hp hq hqS F hF w hw
  let jF' := Algebra.TensorProduct.map (F'.val : F' →+* Kb).toRatAlgHom (AlgHom.id ℚ ℚ_[p])
  refine ⟨jF' ((Algebra.TensorProduct.comm ℚ F' ℚ_[p]).symm z), fun σ hσ ↦ ?_, ?_⟩
  · generalize (Algebra.TensorProduct.comm ℚ F' ℚ_[p]).symm z = z'
    induction z' using TensorProduct.inductionOn with
    | tmul a r =>
      rw [Algebra.TensorProduct.map_tmul, tensorGal_tmul]
      exact congrArg (· ⊗ₜ[ℚ] _) ((IntermediateField.mem_fixedField_iff _ _).mp (hF'KS a.2) σ hσ)
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · rw [← map_pow, ← map_pow, hz]
    clear hz hw ht hfix
    induction w0 using TensorProduct.inductionOn with
    | tmul x a => rfl
    | add x y hx hy => simp only [w, map_add] at hx hy ⊢; rw [hx, hy]


/-- The elements of `S.filter Nat.Prime` are prime. -/
local instance fact_prime_of_mem_filter_prime_div {S : Finset ℕ} (p : S.filter Nat.Prime) :
    Fact (p : ℕ).Prime :=
  ⟨(Finset.mem_filter.mp p.2).2⟩

/-- `J_S` is `q`-divisible for a prime `q ∈ S` if its archimedean component is. -/
private theorem exists_nsmul_eq_of_idelesS_of_real (S : Finset ℕ) {q : ℕ} (hq : q.Prime)
    (hqS : q ∈ S)
    (hreal : ∀ r : Kb ⊗[ℚ] ℝ, (∀ σ ∈ ramKernel K Kb S, tensorGal K ℝ σ r = r) →
      ∃ v : Kb ⊗[ℚ] ℝ, (∀ σ ∈ ramKernel K Kb S, tensorGal K ℝ σ v = v) ∧ v ^ q = r)
    (x : FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S)) :
    ∃ y : FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S), q • y = x := by
  obtain ⟨x, hx⟩ := x
  let u : (SAdeleRing Kb S)ˣ := Additive.toMul x
  have hu (σ) (hσ : σ ∈ ramKernel K Kb S) :
      sAdeleGal Kb S K σ (u : SAdeleRing Kb S) = u := by
    have h := (FixedPoints.mem_addSubgroup _ _ _).mp hx ⟨σ, hσ⟩
    exact congrArg (fun z : IdeleCoeff Kb S ↦
      ((Additive.toMul z : (SAdeleRing Kb S)ˣ) : SAdeleRing Kb S)) h
  have hfin (p : S.filter Nat.Prime) := exists_pow_eq_tensor_padic_of_fixed K Kb S p
    (Finset.mem_coe.mpr (Finset.mem_filter.mp p.2).1) hq (Finset.mem_coe.mpr hqS)
    ((u : SAdeleRing Kb S).1 p)
    ((u.isUnit.map (RingHom.fst _ (Kb ⊗[ℚ] ℝ))).map (Pi.evalRingHom _ p))
    (fun σ hσ ↦ congrArg (fun z : SAdeleRing Kb S ↦ z.1 p) (hu σ hσ))
  choose v hv hvq using hfin
  obtain ⟨r, hr, hrq⟩ := hreal (u : SAdeleRing Kb S).2
    (fun σ hσ ↦ congrArg (fun z : SAdeleRing Kb S ↦ z.2) (hu σ hσ))
  let w : SAdeleRing Kb S := (v, r)
  have hwq : w ^ q = u := Prod.ext (funext fun p ↦ hvq p) hrq
  have hw : IsUnit w := (isUnit_pow_iff hq.ne_zero).mp (hwq ▸ u.isUnit)
  refine ⟨⟨Additive.ofMul hw.unit, (FixedPoints.mem_addSubgroup _ _ _).mpr fun σ ↦
    Additive.toMul.injective (Units.ext ?_)⟩, Subtype.ext (Additive.toMul.injective
      (Units.ext ?_))⟩
  · exact Prod.ext (funext fun p ↦ hv p σ σ.2) (hr σ σ.2)
  · exact hwq

/-- `J_S` is `q`-divisible for every odd prime `q ∈ S`. -/
theorem exists_nsmul_eq_of_idelesS_prime (S : Finset ℕ) {q : ℕ} (hq : q.Prime) (hqS : q ∈ S)
    (hodd : Odd q) (x : FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S)) :
    ∃ y : FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S), q • y = x := by
  have : IsScalarTower ℚ K Kb :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (map_ratCast (algebraMap K Kb) x).symm
  have : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ Kb := Algebra.IsAlgebraic.trans ℚ K Kb
  exact exists_nsmul_eq_of_idelesS_of_real K Kb S hq hqS (fun r hr ↦
    exists_pow_eq_tensor_real_of_fixed (ramKernel K Kb S : Set Gal(Kb/K)) hodd r hr) x

/-- **`J_S` is `q`-divisible for every prime `q ∈ S`**, also for `q = 2`: then `K_S` contains a
square root of `-1`, and the archimedean component of `J_S` is a union of products of copies
of `ℂˣ`. -/
theorem exists_nsmul_eq_of_idelesS_of_mem (S : Finset ℕ) {q : ℕ} (hq : q.Prime) (hqS : q ∈ S)
    (x : FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S)) :
    ∃ y : FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S), q • y = x := by
  rcases hq.eq_two_or_odd' with rfl | hodd
  swap
  · exact exists_nsmul_eq_of_idelesS_prime K Kb S hq hqS hodd x
  have : IsScalarTower ℚ K Kb :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (map_ratCast (algebraMap K Kb) x).symm
  have : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ Kb := Algebra.IsAlgebraic.trans ℚ K Kb
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Kb) (n := 2) two_pos
  have hiS : i ∈ IntermediateField.fixedField (ramKernel K Kb S) :=
    natCast_radical_mem_fixedField_ramKernel (K := K) (S : Set ℕ) hq hqS hq hqS 2 (Or.inr rfl)
      (by rw [pow_succ 2 1, pow_one, pow_mul, hi]; simp)
  exact exists_nsmul_eq_of_idelesS_of_real K Kb S hq hqS
    (fun r hr ↦ exists_pow_eq_tensor_real_of_fixed_of_sq_eq_neg_one
      (ramKernel K Kb S : Set Gal(Kb/K)) hi
      (fun σ hσ ↦ (IntermediateField.mem_fixedField_iff _ _).1 hiS σ hσ) two_ne_zero r hr) x

end Ideles

end SectionConjecture.Standard
