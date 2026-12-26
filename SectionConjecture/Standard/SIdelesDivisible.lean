import SectionConjecture.Standard.SIdeles
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Unramified.Field

/-!
# Divisibility of the `S`-idèles

Let `K` be a number field, `K̄` an algebraic closure, `S` a finite set of rational primes and
`J_S = ∏_{p ∈ S} (K_S ⊗_ℚ ℚ_p)^× × (K_S ⊗_ℚ ℝ)^×` (`idelesS`), realized as the elements of
`IdeleCoeff K̄ S` fixed by `ramKernel`. This file shows that `J_S` is `q`-divisible for every odd
prime `q ∈ S` (`exists_nsmul_eq_of_idelesS_prime`), component by component:
* at the archimedean component, for any set `H` of elements of `Gal(K̄/K)`, every element of
  `(K̄ ⊗_ℚ ℝ)^H` is an `n`-th power of an element of `(K̄ ⊗_ℚ ℝ)^H` for odd `n`
  (`exists_pow_eq_tensor_real_of_fixed`): such an element comes from `F ⊗_ℚ ℝ` for a number field
  `F ⊆ K̄^H`, and `F ⊗_ℚ ℝ` is a finite product of copies of `ℝ` and `ℂ`;
* at the components above `p ∈ S`, the units of `K_S ⊗_ℚ ℚ_p` are `q`-th powers for every prime
  `q ∈ S` (`exists_pow_eq_tensor_padic_of_fixed`, a standard result of
  Neukirch–Schmidt–Wingberg).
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

section Ideles

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

/-- **Standard result.** Let `p` and `q` be primes in a set `S` of rational primes, and `K_S` the
maximal extension of `K` inside `K̄` unramified outside `S` and the archimedean places (the fixed
field of `ramKernel`). Every unit of `K_S ⊗_ℚ ℚ_p = (K̄ ⊗_ℚ ℚ_p)^{ramKernel}` is the `q`-th power
of a unit of `K_S ⊗_ℚ ℚ_p`.

J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
Corollary 10.11.6 and its proof, p. 710: for `S ⊇ S_q ∪ S_∞`, the multiplicative group of
`(k_S)_𝔭` (the union of the completions of the finite subextensions) is `q`-divisible for every
`𝔭 ∈ S(k_S)`; the proof shows that the `S`-idèles `I_S(k_S)` are `q`-divisible, and the
`p`-components of `I_S(k_S)` are the units of `k_S ⊗_ℚ ℚ_p = lim_L ∏_{w ∣ p} L_w`. Searched
Mathlib, TauCeti and openai/math: none has `K_S`. -/
theorem exists_pow_eq_tensor_padic_of_fixed (S : Set ℕ) (p : ℕ) [Fact p.Prime] (hp : p ∈ S)
    {q : ℕ} (hq : q.Prime) (hqS : q ∈ S) (t : Kb ⊗[ℚ] ℚ_[p]) (ht : IsUnit t)
    (hfix : ∀ σ ∈ ramKernel K Kb S, tensorGal K ℚ_[p] σ t = t) :
    ∃ v : Kb ⊗[ℚ] ℚ_[p], (∀ σ ∈ ramKernel K Kb S, tensorGal K ℚ_[p] σ v = v) ∧ v ^ q = t := by
  sorry

/-- The elements of `S.filter Nat.Prime` are prime. -/
local instance fact_prime_of_mem_filter_prime_div {S : Finset ℕ} (p : S.filter Nat.Prime) :
    Fact (p : ℕ).Prime :=
  ⟨(Finset.mem_filter.mp p.2).2⟩

/-- `J_S` is `q`-divisible for every odd prime `q ∈ S`. -/
theorem exists_nsmul_eq_of_idelesS_prime (S : Finset ℕ) {q : ℕ} (hq : q.Prime) (hqS : q ∈ S)
    (hodd : Odd q) (x : FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S)) :
    ∃ y : FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S), q • y = x := by
  have : IsScalarTower ℚ K Kb :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (map_ratCast (algebraMap K Kb) x).symm
  have : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ Kb := Algebra.IsAlgebraic.trans ℚ K Kb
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
  obtain ⟨r, hr, hrq⟩ := exists_pow_eq_tensor_real_of_fixed (ramKernel K Kb S : Set _) hodd
    (u : SAdeleRing Kb S).2 (fun σ hσ ↦ congrArg (fun z : SAdeleRing Kb S ↦ z.2) (hu σ hσ))
  let w : SAdeleRing Kb S := (v, r)
  have hwq : w ^ q = u := Prod.ext (funext fun p ↦ hvq p) hrq
  have hw : IsUnit w := (isUnit_pow_iff hq.ne_zero).mp (hwq ▸ u.isUnit)
  refine ⟨⟨Additive.ofMul hw.unit, (FixedPoints.mem_addSubgroup _ _ _).mpr fun σ ↦
    Additive.toMul.injective (Units.ext ?_)⟩, Subtype.ext (Additive.toMul.injective
      (Units.ext ?_))⟩
  · exact Prod.ext (funext fun p ↦ hv p σ σ.2) (hr σ σ.2)
  · exact hwq

end Ideles

end SectionConjecture.Standard
