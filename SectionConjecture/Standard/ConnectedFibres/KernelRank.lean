import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# When the kernel of a map of projective modules has constant rank

Let `d : D₀ → D₁` be a map of finite projective modules over a Noetherian ring `R`, and suppose that
at every prime, after passing to a flat local extension `A` of the local ring, the kernel of `d`
over `A ⧸ 𝔪ⁿ` contains a free module whose rank is the dimension of the kernel over the residue
field, for all `n`. We prove that the dimension of the kernel of `d` over the residue fields is then
locally constant (`isLocallyConstant_finrank_ker`): by a comparison of lengths and Krull's
intersection theorem, the cokernel of `d` is flat.
-/

open TensorProduct IsLocalRing

universe u

namespace SectionConjecture.Standard.ConnectedFibres

/-- Flatness descends along faithfully flat ring homomorphisms. -/
theorem flat_of_faithfullyFlat {A : Type u} (A' : Type u) {M : Type u} [CommRing A] [CommRing A']
    [Algebra A A'] [Module.FaithfullyFlat A A'] [AddCommGroup M] [Module A M]
    [Module.Flat A' (A' ⊗[A] M)] : Module.Flat A M := by
  refine Module.Flat.iff_lTensor_preserves_injective_linearMap.mpr fun N N' _ _ _ _ g hg => ?_
  have h1 : Function.Injective ((g.lTensor M).lTensor A') := by
    have h2 : Function.Injective (g.lTensor (A' ⊗[A] M)) := by
      have : Module.Flat A (A' ⊗[A] M) := Module.Flat.trans A A' _
      exact Module.Flat.lTensor_preserves_injective_linearMap g hg
    have h3 : (TensorProduct.assoc A A' M N').toLinearMap ∘ₗ g.lTensor (A' ⊗[A] M) =
        (g.lTensor M).lTensor A' ∘ₗ (TensorProduct.assoc A A' M N).toLinearMap := by
      ext; simp
    have h4 := (TensorProduct.assoc A A' M N').injective.comp h2
    have h5 : Function.Injective
        ((g.lTensor M).lTensor A' ∘ₗ (TensorProduct.assoc A A' M N).toLinearMap) := by
      rw [← h3]; exact h4
    exact (Function.Injective.of_comp_iff' _ (TensorProduct.assoc A A' M N).bijective).mp h5
  exact (Module.FaithfullyFlat.lTensor_injective_iff_injective A A' _).mp h1

theorem length_eq_length_ker_add {B M N : Type u} [CommRing B] [AddCommGroup M] [Module B M]
    [AddCommGroup N] [Module B N] (g : M →ₗ[B] N) (hg : Function.Surjective g) :
    Module.length B M = Module.length B (LinearMap.ker g) + Module.length B N :=
  Module.length_eq_add_of_exact _ g (Submodule.subtype_injective _) hg g.exact_subtype_ker_map

theorem length_le_of_injective' {B M N : Type u} [CommRing B] [AddCommGroup M] [Module B M]
    [AddCommGroup N] [Module B N] (g : M →ₗ[B] N) (hg : Function.Injective g) :
    Module.length B M ≤ Module.length B N := Module.length_le_of_injective g hg

theorem length_add_length_coker {B M N P : Type u} [CommRing B] [AddCommGroup M] [Module B M]
    [AddCommGroup N] [Module B N] [AddCommGroup P] [Module B P] (g : M →ₗ[B] N) (p : N →ₗ[B] P)
    (hp : Function.Surjective p) (hgp : Function.Exact g p) :
    Module.length B M + Module.length B P =
      Module.length B (LinearMap.ker g) + Module.length B N := by
  have h1 := length_eq_length_ker_add g.rangeRestrict g.surjective_rangeRestrict
  rw [LinearMap.ker_rangeRestrict] at h1
  have h2 := length_eq_length_ker_add p hp
  rw [LinearMap.exact_iff.mp hgp] at h2
  rw [h1, h2, add_assoc]

/-- A finite module over a Noetherian local ring whose reductions modulo all powers of the maximal
ideal are as long as those of a free module of the same rank is free. -/
theorem free_of_length_le {A C : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [AddCommGroup C] [Module A C] [Module.Finite A C]
    (h : ∀ n : ℕ, n ≠ 0 → (Module.finrank (ResidueField A) (ResidueField A ⊗[A] C) : ℕ∞) *
      Module.length (A ⧸ maximalIdeal A ^ n) (A ⧸ maximalIdeal A ^ n) ≤
        Module.length (A ⧸ maximalIdeal A ^ n) ((A ⧸ maximalIdeal A ^ n) ⊗[A] C)) :
    Module.Free A C := by
  let c := Module.finrank (ResidueField A) (ResidueField A ⊗[A] C)
  let b := Module.finBasis (ResidueField A) (ResidueField A ⊗[A] C)
  choose f hf using fun i => TensorProduct.mk_surjective A C (ResidueField A)
    Ideal.Quotient.mk_surjective (b i)
  let p : (Fin c → A) →ₗ[A] C := Fintype.linearCombination A f
  have hp : Function.Surjective p := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact span_eq_top_of_tmul_eq_basis f b hf
  have hker : LinearMap.ker p = ⊥ := by
    rw [eq_bot_iff, ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := Fin c → A) (maximalIdeal A)
      (Ideal.IsPrime.ne_top inferInstance)]
    refine le_iInf fun n x hx => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      trivial
    let B := A ⧸ maximalIdeal A ^ n
    have : IsArtinianRing B := by
      apply IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing
      refine ⟨⟨inferInstance, Ideal.pow_le_self hn⟩, fun q hq _ => hq.1.le_of_pow_le hq.2⟩
    have h1 : Function.Surjective (p.baseChange B) := LinearMap.lTensor_surjective B hp
    have h2 : Module.length B (B ⊗[A] (Fin c → A)) = c * Module.length B B := by
      rw [(TensorProduct.piScalarRight A B B (Fin c)).length_eq, Module.length_pi]
      simp
    have h3 := length_eq_length_ker_add (p.baseChange B) h1
    have h4 : Module.length B (LinearMap.ker (p.baseChange B)) = 0 := by
      have h5 : Module.length B (B ⊗[A] C) ≠ ⊤ := Module.length_ne_top
      have h6 : Module.length B (LinearMap.ker (p.baseChange B)) + Module.length B (B ⊗[A] C) ≤
          0 + Module.length B (B ⊗[A] C) := by
        rw [← h3, h2, zero_add]
        exact h n hn
      exact le_zero_iff.mp ((ENat.add_le_add_iff_right h5).mp h6)
    have h7 : (1 : B) ⊗ₜ[A] x = 0 := by
      have := Module.length_eq_zero_iff.mp h4
      have hx' : (1 : B) ⊗ₜ[A] x ∈ LinearMap.ker (p.baseChange B) := by
        rw [LinearMap.mem_ker, LinearMap.baseChange_tmul, LinearMap.mem_ker.mp hx, tmul_zero]
      exact congrArg Subtype.val (Subsingleton.elim (⟨_, hx'⟩ : LinearMap.ker (p.baseChange B)) 0)
    have h8 := congrArg (TensorProduct.quotTensorEquivQuotSMul (Fin c → A) (maximalIdeal A ^ n)) h7
    have h9 : TensorProduct.quotTensorEquivQuotSMul (Fin c → A) (maximalIdeal A ^ n)
        ((Ideal.Quotient.mk _ 1) ⊗ₜ x) = 0 := h8.trans (map_zero _)
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul] at h9
    exact (Submodule.Quotient.mk_eq_zero _).mp h9
  exact .of_equiv (LinearEquiv.ofBijective p ⟨LinearMap.ker_eq_bot.mp hker, hp⟩)

section Model

variable {R D₀ D₁ : Type u} [CommRing R] [AddCommGroup D₀] [Module R D₀] [Module.Finite R D₀]
  [Module.Projective R D₀] [AddCommGroup D₁] [Module R D₁] [Module.Finite R D₁]
  [Module.Projective R D₁] (d : D₀ →ₗ[R] D₁)

omit [Module.Finite R D₀] [Module.Projective R D₀] [Module.Finite R D₁]
  [Module.Projective R D₁] in
theorem length_ker_baseChange (B : Type u) [CommRing B] [Algebra R B] :
    Module.length B (B ⊗[R] D₀) + Module.length B (B ⊗[R] (D₁ ⧸ LinearMap.range d)) =
      Module.length B (LinearMap.ker (d.baseChange B)) + Module.length B (B ⊗[R] D₁) :=
  length_add_length_coker (d.baseChange B) ((LinearMap.range d).mkQ.baseChange B)
    (LinearMap.lTensor_surjective B (Submodule.mkQ_surjective _))
    (lTensor_exact B d.exact_map_mkQ_range (Submodule.mkQ_surjective _))

omit [Module.Projective R D₀] [Module.Projective R D₁] in
theorem finrank_ker_baseChange (K : Type u) [Field K] [Algebra R K] :
    Module.finrank K (K ⊗[R] D₀) + Module.finrank K (K ⊗[R] (D₁ ⧸ LinearMap.range d)) =
      Module.finrank K (LinearMap.ker (d.baseChange K)) + Module.finrank K (K ⊗[R] D₁) := by
  have h := length_ker_baseChange d K
  simp only [Module.length_eq_finrank] at h
  exact_mod_cast h

/-- Let `d` be a map of finite projective `R`-modules and `A` a Noetherian local `R`-algebra. If
the kernel of `d` over `A ⧸ 𝔪ⁿ` contains a free module of rank equal to the dimension of the kernel
over the residue field, for all `n`, then the cokernel of `d` is free over `A`. -/
theorem free_coker_of_injective (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra R A] (h : ∀ n : ℕ, n ≠ 0 →
      ∃ j : (Fin (Module.finrank (ResidueField A) (LinearMap.ker (d.baseChange (ResidueField A)))) →
        A ⧸ maximalIdeal A ^ n) →ₗ[A ⧸ maximalIdeal A ^ n]
          LinearMap.ker (d.baseChange (A ⧸ maximalIdeal A ^ n)), Function.Injective j) :
    Module.Free A (A ⊗[R] (D₁ ⧸ LinearMap.range d)) := by
  refine free_of_length_le fun n hn => ?_
  obtain ⟨j, hj⟩ := h n hn
  let B := A ⧸ maximalIdeal A ^ n
  have : IsArtinianRing B := by
    apply IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing
    refine ⟨⟨inferInstance, Ideal.pow_le_self hn⟩, fun q hq _ => hq.1.le_of_pow_le hq.2⟩
  have hl (D : Type u) [AddCommGroup D] [Module R D] [Module.Finite R D] [Module.Projective R D] :
      Module.length B (B ⊗[R] D) =
        Module.finrank (ResidueField A) (ResidueField A ⊗[R] D) * Module.length B B := by
    have : Module.Free A (A ⊗[R] D) := Module.free_of_flat_of_isLocalRing
    let b := Module.finBasis A (A ⊗[R] D)
    rw [← (AlgebraTensorModule.cancelBaseChange R A B B D).length_eq,
      ← (AlgebraTensorModule.cancelBaseChange R A (ResidueField A) (ResidueField A) D).finrank_eq,
      Module.finrank_baseChange, (b.baseChange B).equivFun.length_eq, Module.length_pi]
    simp
  have h1 := length_ker_baseChange d B
  have h2 := finrank_ker_baseChange d (ResidueField A)
  have h3 : Module.length B (Fin (Module.finrank (ResidueField A)
      (LinearMap.ker (d.baseChange (ResidueField A)))) → B) ≤
        Module.length B (LinearMap.ker (d.baseChange B)) :=
    length_le_of_injective' j hj
  have hfin : Module.length B (B ⊗[R] D₀) ≠ ⊤ := Module.length_ne_top
  rw [(AlgebraTensorModule.cancelBaseChange R A (ResidueField A) (ResidueField A) _).finrank_eq,
    (AlgebraTensorModule.cancelBaseChange R A B B _).length_eq]
  refine (ENat.add_le_add_iff_left hfin).mp ?_
  rw [h1, hl D₀, hl D₁, ← add_mul, ← Nat.cast_add, h2, Nat.cast_add, add_mul]
  gcongr
  rw [Module.length_pi] at h3
  simpa using h3

/-- The dimension of the kernel of `d` over residue fields is locally constant if the cokernel of
`d` is flat. -/
theorem isLocallyConstant_finrank_ker_of_flat [IsNoetherianRing R]
    [Module.Flat R (D₁ ⧸ LinearMap.range d)] :
    IsLocallyConstant fun p : PrimeSpectrum R =>
      Module.finrank p.asIdeal.ResidueField
        (LinearMap.ker (d.baseChange p.asIdeal.ResidueField)) := by
  have : Module.FinitePresentation R D₀ := Module.finitePresentation_of_finite R D₀
  have : Module.FinitePresentation R D₁ := Module.finitePresentation_of_finite R D₁
  have : Module.FinitePresentation R (D₁ ⧸ LinearMap.range d) :=
    Module.finitePresentation_of_finite R _
  have h0 := Module.isLocallyConstant_rankAtStalk (R := R) (M := D₀)
  have h1 := Module.isLocallyConstant_rankAtStalk (R := R) (M := D₁)
  have h2 := Module.isLocallyConstant_rankAtStalk (R := R) (M := D₁ ⧸ LinearMap.range d)
  convert (h0.add h2).sub h1 using 1
  ext p
  have h := finrank_ker_baseChange d p.asIdeal.ResidueField
  have h3 (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M] :
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M) =
        Module.rankAtStalk M p := (Module.rankAtStalk_eq p).symm
  rw [h3, h3, h3] at h
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [h, Nat.add_sub_cancel]

/-- The dimension of the kernel of `d` over residue fields is locally constant if at every prime
there is a flat local extension `A` of the local ring such that the kernel of `d` over `A ⧸ 𝔪ⁿ`
contains a free module of rank the dimension of the kernel over the residue field, for all `n`. -/
theorem isLocallyConstant_finrank_ker [IsNoetherianRing R]
    (h : ∀ p : PrimeSpectrum R, ∃ (A : Type u) (_ : CommRing A) (_ : IsLocalRing A)
      (_ : IsNoetherianRing A) (_ : Algebra (Localization.AtPrime p.asIdeal) A)
      (_ : Module.Flat (Localization.AtPrime p.asIdeal) A)
      (_ : IsLocalHom (algebraMap (Localization.AtPrime p.asIdeal) A)) (_ : Algebra R A)
      (_ : IsScalarTower R (Localization.AtPrime p.asIdeal) A), ∀ n : ℕ, n ≠ 0 →
      ∃ j : (Fin (Module.finrank (ResidueField A) (LinearMap.ker (d.baseChange (ResidueField A)))) →
        A ⧸ maximalIdeal A ^ n) →ₗ[A ⧸ maximalIdeal A ^ n]
          LinearMap.ker (d.baseChange (A ⧸ maximalIdeal A ^ n)), Function.Injective j) :
    IsLocallyConstant fun p : PrimeSpectrum R =>
      Module.finrank p.asIdeal.ResidueField
        (LinearMap.ker (d.baseChange p.asIdeal.ResidueField)) := by
  have : Module.Flat R (D₁ ⧸ LinearMap.range d) := by
    let C := D₁ ⧸ LinearMap.range d
    refine Module.flat_of_isLocalized_maximal (S := R) (R := R) C
      (fun P _ => Localization.AtPrime P ⊗[R] C)
      (fun P _ => TensorProduct.mk R (Localization.AtPrime P) C 1) fun P hP => ?_
    obtain ⟨A, _, _, _, _, _, _, _, _, hA⟩ := h ⟨P, hP.isPrime⟩
    have h1 : Module.Free A (A ⊗[R] C) := free_coker_of_injective d A hA
    let Rp := Localization.AtPrime P
    have h2 : Module.FaithfullyFlat Rp A := Module.FaithfullyFlat.of_flat_of_isLocalHom
    have h3 : Module.Flat A (A ⊗[Rp] (Rp ⊗[R] C)) :=
      .of_linearEquiv (AlgebraTensorModule.cancelBaseChange R Rp A A C)
    have h4 : Module.Flat Rp (Rp ⊗[R] C) := flat_of_faithfullyFlat A
    have h5 : Module.Flat R Rp := IsLocalization.flat Rp P.primeCompl
    exact Module.Flat.trans R Rp _
  exact isLocallyConstant_finrank_ker_of_flat d

end Model

end SectionConjecture.Standard.ConnectedFibres
