import SectionConjecture.Foundations.FundamentalInequality
import Mathlib.Algebra.Azumaya.Matrix
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.OrzechProperty
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Azumaya algebras over a discrete valuation ring from splittings over a dense extension

Let `O` be a discrete valuation ring with fraction field `K` and residue field `κ`, and let
`K' / K` be a field extension with a valuation ring `O'` over `O`, such that `K` is dense in `K'`:
`K' = K + O'`. (For example, `K'` is the henselization or the completion of `K`.) If a
finite-dimensional `K`-algebra `A` becomes a matrix algebra `M_n(K')` over `K'`, then `A` comes from
an Azumaya algebra `B` over `O` whose closed fibre is the matrix algebra `M_n(κ)`
(`exists_isAzumaya_of_matrix`).

This is the local step of the local–global principle for Brauer groups: a class of `Br(K)` that
vanishes in `Br(K')` is unramified, that is in the image of `Br(O)`, and its value in `Br(κ)` is
zero.

**Proof.** Take `B = A ∩ M_n(O')`, the elements of `A` whose matrices have coefficients in `O'`.
As `K` is dense in `K'`, denominators can be taken in `K`, so `B` is a finitely generated
`O`-module that spans `A`, and every matrix over `O'` is congruent to an element of `B` modulo a
uniformizer `ϖ` of `O`. An element of `B` whose matrix is divisible by `ϖ` is divisible by `ϖ` in
`B`. So `B / ϖ B = M_n(O' / ϖ O') = M_n(κ)`. A finite free `O`-algebra whose closed fibre is a
nonzero matrix algebra is Azumaya, by Nakayama's lemma (`isAzumaya_of_surjective`).
-/

open IsLocalRing
open scoped TensorProduct

universe u

namespace SectionConjecture.Standard.AzumayaDescent

section Fibres

variable {O : Type*} [CommRing O]

/-- The generic fibre of an `O`-subalgebra `B` of a `K`-algebra `A` that spans `A`, for a domain `O`
with fraction field `K`. -/
theorem nonempty_algEquiv_of_forall_exists_smul_mem [IsDomain O] {K : Type*} [Field K] [Algebra O K]
    [IsFractionRing O K] {A : Type*} [Ring A] [Algebra K A] [Algebra O A] [IsScalarTower O K A]
    (B : Subalgebra O A) (hB : ∀ a : A, ∃ c : O, c ≠ 0 ∧ c • a ∈ B) :
    Nonempty (K ⊗[O] B ≃ₐ[K] A) := by
  have hunit (s : nonZeroDivisors O) : IsUnit (algebraMap O (Module.End O A) s) := by
    have hs : algebraMap O K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
    rw [Module.End.isUnit_iff]
    refine ⟨fun x y h ↦ ?_, fun x ↦ ⟨(algebraMap O K s)⁻¹ • x, ?_⟩⟩
    · change (s : O) • x = (s : O) • y at h
      rw [← algebraMap_smul K, ← algebraMap_smul K (s : O) y] at h
      exact smul_right_injective A hs h
    · change (s : O) • _ = x
      rw [← algebraMap_smul K]
      exact smul_inv_smul₀ hs x
  have : IsLocalizedModule (nonZeroDivisors O) B.val.toLinearMap :=
    { map_units := hunit
      surj := fun a ↦ by
        obtain ⟨c, hc, hca⟩ := hB a
        exact ⟨⟨⟨_, hca⟩, ⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩⟩, rfl⟩
      exists_of_eq := fun {x y} h ↦ ⟨1, by rw [Subtype.ext h]⟩ }
  have hbc : IsBaseChange K B.val.toLinearMap :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors O) K _).mp this
  let g : K ⊗[O] B →ₐ[K] A :=
    Algebra.TensorProduct.lift (Algebra.ofId K A) B.val fun c b ↦ Algebra.commutes c (b : A)
  have hg : g.toLinearMap = hbc.equiv.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun c b ↦ ?_
    change algebraMap K A c * (b : A) = hbc.equiv (c ⊗ₜ b)
    rw [IsBaseChange.equiv_tmul, Algebra.smul_def]
    rfl
  exact ⟨AlgEquiv.ofBijective g (by
    have : (g : K ⊗[O] B → A) = hbc.equiv := congrArg DFunLike.coe hg
    rw [this]
    exact hbc.equiv.bijective)⟩

/-- The closed fibre of an `O`-algebra `B` with a surjection `ρ` onto a `κ`-algebra `C` whose kernel
is `𝔪 B`. -/
theorem nonempty_algEquiv_of_surjective [IsLocalRing O] {B C : Type*} [Ring B] [Algebra O B]
    [Ring C] [Algebra O C] [Algebra (ResidueField O) C] [IsScalarTower O (ResidueField O) C]
    (ρ : B →ₐ[O] C) (hρ : Function.Surjective ρ)
    (hker : ∀ b, ρ b = 0 → ∃ c ∈ maximalIdeal O, ∃ b', b = c • b') :
    Nonempty (ResidueField O ⊗[O] B ≃ₐ[ResidueField O] C) := by
  let g : ResidueField O ⊗[O] B →ₐ[ResidueField O] C :=
    Algebra.TensorProduct.lift (Algebra.ofId _ C) ρ fun c b ↦ Algebra.commutes c (ρ b)
  have hg (b : B) : g (1 ⊗ₜ b) = ρ b := by
    change algebraMap (ResidueField O) C 1 * ρ b = ρ b
    rw [map_one, one_mul]
  have hsurj : ∀ x : ResidueField O ⊗[O] B, ∃ b : B, x = 1 ⊗ₜ b := by
    intro x
    induction x with
    | tmul c b =>
      obtain ⟨c, rfl⟩ := residue_surjective c
      refine ⟨c • b, ?_⟩
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy =>
      obtain ⟨b, rfl⟩ := hx
      obtain ⟨b', rfl⟩ := hy
      exact ⟨b + b', (TensorProduct.tmul_add _ _ _).symm⟩
  refine ⟨AlgEquiv.ofBijective g ⟨(injective_iff_map_eq_zero g).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩⟩
  · obtain ⟨b, rfl⟩ := hsurj x
    rw [hg] at hx
    obtain ⟨c, hc, b', rfl⟩ := hker b hx
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
      ResidueField.algebraMap_eq, (residue_eq_zero_iff c).mpr hc, TensorProduct.zero_tmul]
  · obtain ⟨b, rfl⟩ := hρ y
    exact ⟨1 ⊗ₜ b, hg b⟩

/-- **A finite free algebra over a local ring whose closed fibre is a nonzero matrix algebra is
Azumaya.** By Nakayama's lemma, `B ⊗ B^op → End(B)` is onto, since it is so for the matrix algebra;
and both sides are free of the same rank. -/
theorem isAzumaya_of_surjective [IsLocalRing O] {B : Type*} [Ring B] [Algebra O B]
    [Module.Finite O B] [Module.Free O B] {n : ℕ} [NeZero n]
    (ρ : B →ₐ[O] Matrix (Fin n) (Fin n) (ResidueField O)) (hρ : Function.Surjective ρ)
    (hker : ∀ b, ρ b = 0 → ∃ c ∈ maximalIdeal O, ∃ b', b = c • b') : IsAzumaya O B := by
  have hmat : IsAzumaya (ResidueField O) (Matrix (Fin n) (Fin n) (ResidueField O)) :=
    IsAzumaya.matrix _ _
  have : Nontrivial B := hρ.nontrivial
  have hmem {b : B} (c) (hc : c ∈ maximalIdeal O) : ρ (c • b) = 0 := by
    rw [map_smul, ← algebraMap_smul (ResidueField O), ResidueField.algebraMap_eq,
      (residue_eq_zero_iff c).mpr hc, zero_smul]
  let β := Module.Free.chooseBasis O B
  -- the elements of `M_n(κ) ⊗ M_n(κ)^op` lift to `B ⊗ B^op`
  have hlift (z : Matrix (Fin n) (Fin n) (ResidueField O) ⊗[ResidueField O]
      (Matrix (Fin n) (Fin n) (ResidueField O))ᵐᵒᵖ) : ∃ w : B ⊗[O] Bᵐᵒᵖ, ∀ b,
        ρ (AlgHom.mulLeftRight O B w b) = AlgHom.mulLeftRight (ResidueField O) _ z (ρ b) := by
    induction z with
    | tmul x y =>
      obtain ⟨x, rfl⟩ := hρ x
      obtain ⟨y', hy⟩ := hρ y.unop
      refine ⟨x ⊗ₜ .op y', fun b ↦ ?_⟩
      rw [AlgHom.mulLeftRight_apply, AlgHom.mulLeftRight_apply, map_mul, map_mul, ← hy,
        MulOpposite.unop_op]
    | add z z' hz hz' =>
      obtain ⟨w, hw⟩ := hz
      obtain ⟨w', hw'⟩ := hz'
      refine ⟨w + w', fun b ↦ ?_⟩
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hw, hw']
  have hsurj : Function.Surjective (AlgHom.mulLeftRight O B) := by
    suffices h : (⊤ : Submodule O (Module.End O B)) ≤
        LinearMap.range (AlgHom.mulLeftRight O B).toLinearMap from
      fun φ ↦ h (Submodule.mem_top (x := φ))
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal O) Module.Finite.fg_top
      (maximalIdeal_le_jacobson _) fun φ _ ↦ ?_
    -- the endomorphism of `M_n(κ)` induced by `φ`
    have hφ : LinearMap.ker ρ.toLinearMap ≤ LinearMap.ker (ρ.toLinearMap ∘ₗ φ) := fun b hb ↦ by
      obtain ⟨c, hc, b', rfl⟩ := hker b hb
      change ρ (φ (c • b')) = 0
      rw [map_smul]
      exact hmem c hc
    let φ' : Matrix (Fin n) (Fin n) (ResidueField O) →ₗ[O]
        Matrix (Fin n) (Fin n) (ResidueField O) :=
      ((LinearMap.ker ρ.toLinearMap).liftQ (ρ.toLinearMap ∘ₗ φ) hφ) ∘ₗ
        (ρ.toLinearMap.quotKerEquivOfSurjective hρ).symm.toLinearMap
    have hφ' (b : B) : φ' (ρ b) = ρ (φ b) := by
      have h : (ρ.toLinearMap.quotKerEquivOfSurjective hρ).symm (ρ b) =
          Submodule.Quotient.mk b := by
        rw [LinearEquiv.symm_apply_eq]
        rfl
      change Submodule.liftQ _ _ hφ ((ρ.toLinearMap.quotKerEquivOfSurjective hρ).symm (ρ b)) = _
      rw [h]
      rfl
    obtain ⟨z, hz⟩ := hmat.bij.2 (φ'.extendScalarsOfSurjective residue_surjective)
    obtain ⟨w, hw⟩ := hlift z
    have hψ (b : B) : ρ ((φ - AlgHom.mulLeftRight O B w) b) = 0 := by
      rw [LinearMap.sub_apply, map_sub, hw, hz, ← hφ']
      exact sub_self _
    choose c hc b' hb' using fun i ↦ hker _ (hψ (β i))
    have hsum : φ - AlgHom.mulLeftRight O B w = ∑ i, c i • (β.coord i).smulRight (b' i) := by
      refine β.ext fun i ↦ ?_
      rw [hb', LinearMap.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Finsupp.single_eq_of_ne hj]
      · simp
    rw [← sub_add_cancel φ (AlgHom.mulLeftRight O B w), add_comm]
    refine Submodule.add_mem_sup ⟨w, rfl⟩ ?_
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hc i) Submodule.mem_top
  have : Module.Free O Bᵐᵒᵖ := Module.Free.of_equiv (MulOpposite.opLinearEquiv O)
  let ε : Module.End O B ≃ₗ[O] B ⊗[O] Bᵐᵒᵖ := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_linearMap, Module.finrank_tensorProduct,
      (MulOpposite.opLinearEquiv O : B ≃ₗ[O] Bᵐᵒᵖ).finrank_eq])
  have hinj : Function.Injective (AlgHom.mulLeftRight O B) := by
    have h := OrzechProperty.injective_of_surjective_endomorphism
      (ε.toLinearMap ∘ₗ (AlgHom.mulLeftRight O B).toLinearMap) (ε.surjective.comp hsurj)
    exact Function.Injective.of_comp (f := ε) h
  exact { bij := ⟨hinj, hsurj⟩ }

end Fibres

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {O : ValuationSubring K}
  {O' : ValuationSubring K'}

/-- Scaling the density of `K` in `K'`. -/
theorem exists_mul_sub_mem (hd : ∀ a : K', ∃ b : K, a - algebraMap K K' b ∈ O') {c : K}
    (hc : c ≠ 0) (a : K') :
    ∃ b : K, ∃ t ∈ O', a = algebraMap K K' b + algebraMap K K' c * t := by
  obtain ⟨b, hb⟩ := hd ((algebraMap K K' c)⁻¹ * a)
  refine ⟨c * b, _, hb, ?_⟩
  have : algebraMap K K' c ≠ 0 := (map_ne_zero _).mpr hc
  rw [map_mul]
  field_simp
  ring

/-- Finitely many elements of `K'` have a common denominator in `O`, if `K` is dense in `K'`. -/
theorem exists_forall_mul_mem (hO : O'.comap (algebraMap K K') = O)
    (hd : ∀ a : K', ∃ b : K, a - algebraMap K K' b ∈ O') {ι : Type*} [Finite ι] (x : ι → K') :
    ∃ c : K, c ≠ 0 ∧ c ∈ O ∧ ∀ i, algebraMap K K' c * x i ∈ O' := by
  have h1 (a : K') : ∃ c : K, c ≠ 0 ∧ c ∈ O ∧ algebraMap K K' c * a ∈ O' := by
    obtain ⟨b, hb⟩ := hd a
    by_cases hbO : b ∈ O
    · refine ⟨1, one_ne_zero, O.one_mem, ?_⟩
      rw [← hO] at hbO
      rw [map_one, one_mul, ← sub_add_cancel a (algebraMap K K' b)]
      exact O'.add_mem _ _ hb hbO
    · have hb0 : b ≠ 0 := fun h ↦ hbO (h ▸ O.zero_mem)
      have hbi : b⁻¹ ∈ O := (O.mem_or_inv_mem b).resolve_left hbO
      refine ⟨b⁻¹, inv_ne_zero hb0, hbi, ?_⟩
      have h2 : algebraMap K K' b⁻¹ * a =
          algebraMap K K' b⁻¹ * (a - algebraMap K K' b) + 1 := by
        rw [mul_sub, ← map_mul, inv_mul_cancel₀ hb0, map_one, sub_add_cancel]
      rw [← hO] at hbi
      rw [h2]
      exact O'.add_mem _ _ (O'.mul_mem _ _ hbi hb) O'.one_mem
  cases nonempty_fintype ι
  classical
  choose c hc0 hcO hc using fun i ↦ h1 (x i)
  refine ⟨∏ i, c i, Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc0 i, prod_mem fun i _ ↦ hcO i,
    fun i ↦ ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm (c i), map_mul, mul_assoc]
  refine O'.mul_mem _ _ ?_ (hc i)
  have : ∏ j ∈ Finset.univ.erase i, c j ∈ O'.comap (algebraMap K K') :=
    hO ▸ prod_mem fun j _ ↦ hcO j
  exact this

/-- If `K` is dense in `K'`, then `O'` and `O` have the same residue field, and a uniformizer of `O`
generates the maximal ideal of `O'`: there is a ring homomorphism `O' → κ` that extends the residue
map of `O` and has kernel `ϖ O'`. -/
theorem exists_residue_extension [IsDiscreteValuationRing O]
    (hO : O'.comap (algebraMap K K') = O)
    (hd : ∀ a : K', ∃ b : K, a - algebraMap K K' b ∈ O') {ϖ : O} (hϖ : Irreducible ϖ) :
    ∃ r : O' →+* ResidueField O,
      (∀ x : O, r (FundamentalInequality.toMap hO x) = residue O x) ∧
      ∀ t : O', r t = 0 → ∃ t' : O', t = FundamentalInequality.toMap hO ϖ * t' := by
  have hϖ0 : (ϖ : K) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
  have hdec (t : O') : ∃ (y : O) (s : O'), t = FundamentalInequality.toMap hO y +
      FundamentalInequality.toMap hO ϖ * s := by
    obtain ⟨b, s, hs, h⟩ := exists_mul_sub_mem hd hϖ0 (t : K')
    have hb : b ∈ O := by
      have h1 : algebraMap K K' b = t - algebraMap K K' ϖ * s := by rw [h, add_sub_cancel_right]
      rw [← hO, ValuationSubring.mem_comap, h1]
      exact O'.sub_mem t.2 (O'.mul_mem _ _ (FundamentalInequality.toMap hO ϖ).2 hs)
    exact ⟨⟨b, hb⟩, ⟨s, hs⟩, Subtype.ext h⟩
  have := FundamentalInequality.isLocalHom_toMap hO
  have hϖm : FundamentalInequality.toMap hO ϖ ∈ maximalIdeal O' :=
    map_nonunit _ _ ((mem_maximalIdeal _).mpr hϖ.not_isUnit)
  let j : ResidueField O →+* ResidueField O' :=
    ResidueField.map (FundamentalInequality.toMap hO)
  have hj (x : O) : j (residue O x) = residue O' (FundamentalInequality.toMap hO x) := rfl
  have hjb : Function.Bijective j := by
    refine ⟨j.injective, fun y ↦ ?_⟩
    obtain ⟨t, rfl⟩ := residue_surjective y
    obtain ⟨y, s, rfl⟩ := hdec t
    refine ⟨residue O y, ?_⟩
    rw [hj, map_add, map_mul, (residue_eq_zero_iff _).mpr hϖm, zero_mul, add_zero]
  let e := RingEquiv.ofBijective j hjb
  refine ⟨(e.symm : ResidueField O' →+* ResidueField O).comp (residue O'), fun x ↦ ?_,
    fun t ht ↦ ?_⟩
  · exact e.symm_apply_eq.mpr rfl
  · have ht0 : residue O' t = 0 := (map_eq_zero_iff _ e.symm.injective).mp ht
    obtain ⟨y, s, rfl⟩ := hdec t
    rw [map_add, map_mul, (residue_eq_zero_iff _).mpr hϖm, zero_mul, add_zero, ← hj,
      map_eq_zero_iff _ j.injective, residue_eq_zero_iff, hϖ.maximalIdeal_eq,
      Ideal.mem_span_singleton'] at ht0
    obtain ⟨z, rfl⟩ := ht0
    exact ⟨FundamentalInequality.toMap hO z + s, by rw [map_mul]; ring⟩

/-- **An algebra that is split by a dense extension comes from an Azumaya algebra with split closed
fibre.** Let `O` be a discrete valuation ring with fraction field `K` and residue field `κ`, and
`K' / K` a field extension with a valuation ring `O'` over `O` such that `K' = K + O'`. If
`K' ⊗ A` is a matrix algebra over `K'`, for a finite-dimensional `K`-algebra `A ≠ 0`, then
`A = K ⊗ B` for an Azumaya algebra `B` over `O` such that `κ ⊗ B` is a matrix algebra over `κ`. -/
theorem exists_isAzumaya_of_matrix [IsDiscreteValuationRing O]
    (hO : O'.comap (algebraMap K K') = O)
    (hd : ∀ a : K', ∃ b : K, a - algebraMap K K' b ∈ O') {A : Type u} [Ring A] [Nontrivial A]
    [Algebra K A] [FiniteDimensional K A] {n : ℕ}
    (e : K' ⊗[K] A ≃ₐ[K'] Matrix (Fin n) (Fin n) K') :
    ∃ (B : Type u) (_ : Ring B) (_ : Algebra O B), IsAzumaya O B ∧ Nonempty (K ⊗[O] B ≃ₐ[K] A) ∧
      Nonempty (ResidueField O ⊗[O] B ≃ₐ[ResidueField O]
        Matrix (Fin n) (Fin n) (ResidueField O)) := by
  classical
  have : NeZero n := ⟨by
    rintro rfl
    have : Nontrivial (K' ⊗[K] A) := Module.FaithfullyFlat.lTensor_nontrivial K K' A
    exact not_subsingleton (K' ⊗[K] A) e.toEquiv.subsingleton⟩
  let : Algebra O A := Algebra.compHom A (algebraMap O K)
  have : IsScalarTower O K A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f : A →ₐ[K] Matrix (Fin n) (Fin n) K' :=
    (e.toAlgHom.restrictScalars K).comp Algebra.TensorProduct.includeRight
  have hf (a : A) : f a = e (1 ⊗ₜ a) := rfl
  have hfs (c : K) (a : A) (i j) : f (c • a) i j = algebraMap K K' c * f a i j := by
    rw [map_smul, Matrix.smul_apply, Algebra.smul_def]
  let B : Subalgebra O A :=
    { carrier := {a | ∀ i j, f a i j ∈ O'}
      mul_mem' := fun {a b} ha hb i j ↦ by
        rw [map_mul, Matrix.mul_apply]
        exact sum_mem fun k _ ↦ O'.mul_mem _ _ (ha i k) (hb k j)
      add_mem' := fun {a b} ha hb i j ↦ by
        rw [map_add]
        exact O'.add_mem _ _ (ha i j) (hb i j)
      algebraMap_mem' := fun c i j ↦ by
        have h : algebraMap O A c = (c : K) • (1 : A) := by
          rw [← Algebra.algebraMap_eq_smul_one]
          rfl
        rw [h, hfs, map_one]
        refine O'.mul_mem _ _ (FundamentalInequality.toMap hO c).2 ?_
        rw [Matrix.one_apply]
        split_ifs
        exacts [O'.one_mem, O'.zero_mem] }
  have hBmem (a : A) : a ∈ B ↔ ∀ i j, f a i j ∈ O' := Iff.rfl
  let bA := Module.finBasis K A
  let bA' := Algebra.TensorProduct.basis K' bA
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hϖ0 : (ϖ : K) ≠ 0 := fun h ↦ hϖ.ne_zero (Subtype.ext h)
  -- `B` spans `A`
  have hspan (a : A) : ∃ c : O, c ≠ 0 ∧ c • a ∈ B := by
    obtain ⟨c, hc0, hcO, hc⟩ := exists_forall_mul_mem hO hd fun q : Fin n × Fin n ↦ f a q.1 q.2
    refine ⟨⟨c, hcO⟩, fun h ↦ hc0 (congrArg Subtype.val h), fun i j ↦ ?_⟩
    have h := hc (i, j)
    rwa [← hfs] at h
  -- `B` is finite free over `O`
  obtain ⟨d, hd0, -, hd1⟩ := exists_forall_mul_mem hO hd
    fun q : (Fin n × Fin n) × Fin (Module.finrank K A) ↦
      bA'.repr (e.symm (Matrix.single q.1.1 q.1.2 1)) q.2
  have hrepr (b : B) (i) : d * bA.repr b i ∈ O := by
    have h1 : (1 : K') ⊗ₜ[K] (b : A) =
        ∑ j, ∑ k, f b j k • e.symm (Matrix.single j k 1) := by
      apply e.injective
      rw [← hf, map_sum]
      conv_lhs => rw [Matrix.matrix_eq_sum_single (f b)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, e.apply_symm_apply, Matrix.smul_single, smul_eq_mul, mul_one]
    have h2 : algebraMap K K' (bA.repr b i) = bA'.repr ((1 : K') ⊗ₜ[K] (b : A)) i := by
      simp [bA', Algebra.TensorProduct.basis_repr_tmul]
    refine (SetLike.ext_iff.mp hO _).mp ?_
    rw [ValuationSubring.mem_comap, map_mul, h2, h1]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine sum_mem fun j _ ↦ sum_mem fun k _ ↦ ?_
    rw [mul_left_comm]
    exact O'.mul_mem _ _ (b.2 j k) (hd1 ((j, k), i))
  let u : B →ₗ[O] (Fin (Module.finrank K A) → O) :=
    { toFun := fun b i ↦ ⟨_, hrepr b i⟩
      map_add' := fun b b' ↦ by
        ext i
        simp [mul_add]
      map_smul' := fun c b ↦ by
        ext i
        have h : ((c • b : B) : A) = (c : K) • (b : A) := rfl
        simp [h, mul_left_comm] }
  have hu : Function.Injective u := by
    intro b b' h
    refine Subtype.ext (bA.repr.injective (Finsupp.ext fun i ↦ ?_))
    exact mul_left_cancel₀ hd0 (congrArg Subtype.val (congrFun h i))
  have : Module.Finite O B := Module.Finite.of_injective u hu
  have : Module.Free O B := Module.Free.of_equiv (LinearEquiv.ofInjective u hu).symm
  -- the reduction `B → M_n(κ)`
  obtain ⟨r, hr, hrker⟩ := exists_residue_extension hO hd hϖ
  let ρ₀ : B →+* Matrix (Fin n) (Fin n) O' :=
    { toFun := fun b ↦ Matrix.of fun i j ↦ ⟨f b i j, b.2 i j⟩
      map_one' := by
        ext i j
        simp [Matrix.one_apply, apply_ite Subtype.val]
      map_mul' := fun b b' ↦ by
        ext i j
        simp [Matrix.mul_apply]
      map_zero' := by
        ext i j
        simp
      map_add' := fun b b' ↦ by
        ext i j
        simp }
  let ρ : B →ₐ[O] Matrix (Fin n) (Fin n) (ResidueField O) :=
    { toRingHom := r.mapMatrix.comp ρ₀
      commutes' := fun c ↦ by
        have h : ((algebraMap O B c : B) : A) = (c : K) • (1 : A) :=
          Algebra.algebraMap_eq_smul_one (c : K)
        ext i j
        change r ⟨f (algebraMap O B c : B) i j, _⟩ = _
        have h' : (⟨f (algebraMap O B c : B) i j, (algebraMap O B c).2 i j⟩ : O') =
            FundamentalInequality.toMap hO c * (1 : Matrix (Fin n) (Fin n) O') i j := by
          refine Subtype.ext ?_
          change f (algebraMap O B c : B) i j = _
          rw [h, hfs, map_one]
          simp [Matrix.one_apply, apply_ite Subtype.val]
        rw [h', map_mul, hr, Matrix.algebraMap_matrix_apply, Matrix.one_apply]
        split_ifs
        · rw [map_one, mul_one]
          rfl
        · rw [map_zero, mul_zero] }
  have hρa (b : B) (i j) : ρ b i j = r ⟨f b i j, b.2 i j⟩ := rfl
  have hρ : Function.Surjective ρ := by
    intro X
    choose x hx using fun i j ↦ residue_surjective (X i j)
    let a := e.symm (Matrix.of fun i j ↦ algebraMap K K' (x i j))
    obtain ⟨c, hc0, -, hc⟩ := exists_forall_mul_mem hO hd
      fun q : (Fin n × Fin n) × Fin (Module.finrank K A) ↦ f (bA q.2) q.1.1 q.1.2
    choose y s hs hys using fun i ↦ exists_mul_sub_mem hd (mul_ne_zero hϖ0 hc0) (bA'.repr a i)
    have ha : (Matrix.of fun i j ↦ algebraMap K K' (x i j)) =
        ∑ i, bA'.repr a i • f (bA i) := by
      have h := congrArg e (bA'.sum_repr a)
      rw [e.apply_symm_apply, map_sum] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Algebra.TensorProduct.basis_apply, hf]
    let t (j k) : O' := ∑ i, ⟨s i, hs i⟩ * ⟨_, hc ((j, k), i)⟩
    have hb (j k) : f (∑ i, y i • bA i) j k = (FundamentalInequality.toMap hO (x j k) -
        FundamentalInequality.toMap hO ϖ * t j k : O') := by
      have h := congrFun (congrFun ha j) k
      rw [Matrix.of_apply, Matrix.sum_apply] at h
      rw [map_sum, Matrix.sum_apply]
      push_cast [t]
      rw [FundamentalInequality.coe_toMap, FundamentalInequality.coe_toMap, h, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hfs, Matrix.smul_apply, smul_eq_mul, hys, map_mul]
      ring
    refine ⟨⟨∑ i, y i • bA i, fun j k ↦ hb j k ▸ Subtype.prop _⟩, ?_⟩
    ext j k
    rw [hρa]
    have h : (⟨_, (hb j k ▸ Subtype.prop _ : f (∑ i, y i • bA i) j k ∈ O')⟩ : O') =
      FundamentalInequality.toMap hO (x j k) - FundamentalInequality.toMap hO ϖ * t j k :=
      Subtype.ext (hb j k)
    rw [h, map_sub, map_mul, hr, hr, hx, (residue_eq_zero_iff ϖ).mpr
      ((mem_maximalIdeal _).mpr hϖ.not_isUnit), zero_mul, sub_zero]
  have hker (b : B) (hb : ρ b = 0) : ∃ c ∈ maximalIdeal O, ∃ b', b = c • b' := by
    choose t ht using fun i j ↦ hrker ⟨f b i j, b.2 i j⟩ (congrFun (congrFun hb i) j)
    refine ⟨ϖ, (mem_maximalIdeal _).mpr hϖ.not_isUnit, ⟨(ϖ : K)⁻¹ • (b : A), fun i j ↦ ?_⟩,
      Subtype.ext (smul_inv_smul₀ hϖ0 (b : A)).symm⟩
    have h : f b i j = algebraMap K K' ϖ * t i j := congrArg Subtype.val (ht i j)
    rw [hfs, h, map_inv₀, inv_mul_cancel_left₀ ((map_ne_zero _).mpr hϖ0)]
    exact (t i j).2
  exact ⟨B, inferInstance, inferInstance, isAzumaya_of_surjective ρ hρ hker,
    nonempty_algEquiv_of_forall_exists_smul_mem B hspan, nonempty_algEquiv_of_surjective ρ hρ hker⟩

end SectionConjecture.Standard.AzumayaDescent
