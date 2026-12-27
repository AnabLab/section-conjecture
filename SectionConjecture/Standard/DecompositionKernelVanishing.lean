import SectionConjecture.Standard.FiniteLocalDualityTwo
import SectionConjecture.Standard.LocalDivisibleVanishing
import SectionConjecture.Standard.SIdelesDivisible

/-!
# The kernel of the decomposition map `G_L → G_S` is acyclic for trivial modules supported on `S`

Let `K` be a number field, `K_S` the maximal extension of `K` in `K̄` unramified outside `S` and
the archimedean places, `L` the completion of `K` at a place above a prime `p ∈ S`, and
`ι : K̄ → L̄` a `K`-embedding. The kernel `N` of `decompHomS ι S : G_L → G_S` is the absolute Galois
group of `F = L · ι(K_S)`. For a prime `q ∈ S`:

* `F ⊇ μ_q`, because `K_S ⊇ μ_q`;
* `Fˣ` is `q`-divisible (`exists_pow_eq_of_fixed_ker_decompHomS`). As `L = K ℚ_p`, the map
  `K_S ⊗_ℚ ℚ_p → F` is onto, every element of `Fˣ` lifts to a unit, and the units of
  `K_S ⊗_ℚ ℚ_p` are `q`-th powers (`exists_pow_eq_tensor_padic_of_fixed`,
  Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed., Corollary 10.11.6).

So `Hⁱ(N, M) = 0` for `i ≥ 1` and every finite trivial `N`-module `M` whose order has its prime
factors in `S` (`subsingleton_continuousCohomology_ker_decompHomS`), by
`Standard/LocalDivisibleVanishing.lean`.
-/

namespace SectionConjecture.Standard

open CategoryTheory PartI TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
open scoped TensorProduct

section LiftUnit

variable {k A E : Type*} [Field k] [CommRing A] [Field E]

/-- Let `T : A → E` be a ring homomorphism to a field, `φ : k → A` a ring homomorphism from a
field and `t ∈ A` integral over `k` with `T t ≠ 0`. Then some polynomial in `t` over `k` is a unit
of `A` with the same image as `t`: if `X ^ a * g` with `g(0) ≠ 0` kills `t`, take `t + g(t)`. -/
theorem exists_isUnit_eval₂_map_eq (φ : k →+* A) (T : A →+* E) (t : A)
    (ht : φ.IsIntegralElem t) (h0 : T t ≠ 0) :
    ∃ f : Polynomial k, IsUnit (f.eval₂ φ t) ∧ T (f.eval₂ φ t) = T t := by
  obtain ⟨m, hm, hmt⟩ := ht
  obtain ⟨g, hg, hXg⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd m hm.ne_zero 0
  set a := m.rootMultiplicity 0
  rw [Polynomial.C_0, sub_zero] at hg hXg
  have hcX : IsCoprime (Polynomial.X : Polynomial k) g :=
    (Polynomial.irreducible_X.coprime_iff_not_dvd).2 hXg
  have h₁ : IsCoprime (Polynomial.X + g) (Polynomial.X ^ a) := by
    refine IsCoprime.pow_right ?_
    simpa [add_comm] using hcX.symm.add_mul_left_left 1
  have h₂ : IsCoprime (Polynomial.X + g) g := by
    simpa using hcX.add_mul_left_left 1
  have hc : IsCoprime (Polynomial.X + g) m := by
    rw [hg]
    exact h₁.mul_right h₂
  have hTg : T (g.eval₂ φ t) = 0 := by
    have h := congrArg T hmt
    rw [hg, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, map_mul, map_pow, map_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ h0)
  refine ⟨Polynomial.X + g, ?_, ?_⟩
  · obtain ⟨u, v, huv⟩ := hc
    have h := congrArg (Polynomial.eval₂ φ t) huv
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hmt, mul_zero, add_zero,
      Polynomial.eval₂_one] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_X, map_add, hTg, add_zero]

end LiftUnit

section Kernel

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb] (S : Set ℕ) (p : ℕ) [Fact p.Prime]
  (L : Type) [Field L] [CharZero L] [Algebra K L] [Algebra ℚ_[p] L]
  (ι : Kb →ₐ[K] AlgebraicClosure L)

/-- The map `K̄ ⊗_ℚ ℚ_p → L̄`, `a ⊗ b ↦ ι(a) b`. -/
private noncomputable def placeMap : Kb ⊗[ℚ] ℚ_[p] →ₐ[ℚ] AlgebraicClosure L :=
  Algebra.TensorProduct.lift ι.toRingHom.toRatAlgHom
    (algebraMap ℚ_[p] (AlgebraicClosure L)).toRatAlgHom fun _ _ ↦ Commute.all _ _

omit [NumberField K] [IsAlgClosure K Kb] in
private theorem placeMap_tmul (a : Kb) (b : ℚ_[p]) :
    placeMap K Kb p L ι (a ⊗ₜ b) = ι a * algebraMap L _ (algebraMap ℚ_[p] L b) := by
  rw [placeMap, Algebra.TensorProduct.lift_tmul, ← IsScalarTower.algebraMap_apply]
  rfl

omit [NumberField K] in
private theorem placeMap_tensorGal (σ : Gal(AlgebraicClosure L/L)) (y : Kb ⊗[ℚ] ℚ_[p]) :
    placeMap K Kb p L ι (tensorGal K ℚ_[p] (decompHom ι σ) y) = σ (placeMap K Kb p L ι y) := by
  induction y with
  | add y z hy hz => simp only [_root_.map_add, hy, hz]
  | tmul a b =>
    rw [tensorGal_tmul, placeMap_tmul, placeMap_tmul, map_mul, AlgEquiv.commutes]
    exact congrArg (· * _) (decompHom_spec ι σ a)

/-- The elements of `K̄ ⊗_ℚ ℚ_p` fixed by `ramKernel`, that is `K_S ⊗_ℚ ℚ_p`. -/
private noncomputable def fixedTensor : Subring (Kb ⊗[ℚ] ℚ_[p]) where
  carrier := {t | ∀ σ ∈ ramKernel K Kb S, tensorGal K ℚ_[p] σ t = t}
  mul_mem' ha hb σ hσ := by rw [map_mul, ha σ hσ, hb σ hσ]
  one_mem' _ _ := map_one _
  add_mem' ha hb σ hσ := by rw [_root_.map_add, ha σ hσ, hb σ hσ]
  zero_mem' _ _ := _root_.map_zero _
  neg_mem' ha σ hσ := by rw [_root_.map_neg, ha σ hσ]

variable {K Kb S p L}

omit [NumberField K] [CharZero Kb] [CharZero L] in
/-- The kernel of the decomposition map consists of the `σ` that restrict into `ramKernel`. -/
private theorem mem_ker_decompHomS_iff (σ : Field.absoluteGaloisGroup L) :
    σ ∈ (decompHomS ι S : Field.absoluteGaloisGroup L →* GalS K Kb S).ker ↔
      decompHom ι σ ∈ ramKernel K Kb S :=
  QuotientGroup.eq_one_iff _

/-- Every element of `L̄` fixed by `ker (G_L → G_S)` is the image of an element of
`K_S ⊗_ℚ ℚ_p`. -/
private theorem exists_placeMap_eq
    (hL : Function.Surjective (Algebra.TensorProduct.productMap
      (algebraMap ℚ_[p] L).toRatAlgHom (algebraMap K L).toRatAlgHom))
    (x : AlgebraicClosure L)
    (hx : ∀ σ : Gal(AlgebraicClosure L/L),
      σ ∈ (decompHomS ι S : Field.absoluteGaloisGroup L →* GalS K Kb S).ker → σ x = x) :
    ∃ t ∈ fixedTensor K Kb S p, placeMap K Kb p L ι t = x := by
  have : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic
  have : IsGalois K Kb := { to_normal := IsAlgClosure.normal K Kb }
  -- the image of `K_S ⊗ ℚ_p` is an intermediate field of `L̄ / L`
  let B : Subring (AlgebraicClosure L) := (fixedTensor K Kb S p).map (placeMap K Kb p L ι)
  have hB (l : L) : algebraMap L (AlgebraicClosure L) l ∈ B := by
    obtain ⟨z, rfl⟩ := hL l
    induction z with
    | add y z hy hz => rw [_root_.map_add, _root_.map_add]; exact B.add_mem hy hz
    | tmul b a =>
      refine ⟨algebraMap K Kb a ⊗ₜ b, fun σ _ ↦ by rw [tensorGal_tmul, AlgEquiv.commutes], ?_⟩
      change placeMap K Kb p L ι _ = _
      rw [placeMap_tmul, AlgHom.commutes, Algebra.TensorProduct.productMap_apply_tmul, map_mul,
        mul_comm, IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
      rfl
  let B' : Subalgebra L (AlgebraicClosure L) := { B with algebraMap_mem' := hB }
  let M : IntermediateField L (AlgebraicClosure L) :=
    B'.toIntermediateField' (Subalgebra.isField_of_algebraic B')
  suffices hxM : x ∈ M by
    obtain ⟨t, ht, rfl⟩ := hxM
    exact ⟨t, ht, rfl⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup M, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  refine hx σ ((mem_ker_decompHomS_iff ι σ).2 ?_)
  have hram := InfiniteGalois.fixingSubgroup_fixedField
    (⟨ramKernel K Kb S, isClosed_ramKernel K Kb S⟩ : ClosedSubgroup Gal(Kb/K))
  refine hram.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha ↦ ?_)
  refine ι.injective ((decompHom_spec ι σ a).trans ?_)
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ ?_
  refine ⟨a ⊗ₜ 1, fun τ hτ ↦ ?_, ?_⟩
  · rw [tensorGal_tmul, (IntermediateField.mem_fixedField_iff _ _).1 ha τ hτ]
  · change placeMap K Kb p L ι _ = _
    rw [placeMap_tmul, map_one, map_one, mul_one]

/-- Every element of `K̄ ⊗_ℚ ℚ_p` is integral over `ℚ_p`. -/
private theorem isIntegralElem_tensor (K : Type) [Field K] [NumberField K] [Algebra K Kb]
    [IsAlgClosure K Kb] (t : Kb ⊗[ℚ] ℚ_[p]) :
    (Algebra.TensorProduct.includeRight : ℚ_[p] →ₐ[ℚ] Kb ⊗[ℚ] ℚ_[p]).toRingHom.IsIntegralElem
      t := by
  have : IsScalarTower ℚ K Kb :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (map_ratCast (algebraMap K Kb) x).symm
  have : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ Kb := Algebra.IsAlgebraic.trans ℚ K Kb
  induction t with
  | add y z hy hz => exact hy.add _ hz
  | tmul a b =>
    have h : a ⊗ₜ[ℚ] b = (a ⊗ₜ 1) *
        (Algebra.TensorProduct.includeRight : ℚ_[p] →ₐ[ℚ] Kb ⊗[ℚ] ℚ_[p]).toRingHom b := by
      change _ = a ⊗ₜ[ℚ] (1 : ℚ_[p]) * (1 : Kb) ⊗ₜ[ℚ] b
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h]
    refine RingHom.IsIntegralElem.mul _ ?_ (RingHom.isIntegralElem_map _)
    obtain ⟨f, hf, hfa⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).isIntegral
    refine ⟨f.map (algebraMap ℚ ℚ_[p]), hf.map _, ?_⟩
    have h' := congrArg (Algebra.TensorProduct.includeLeft : Kb →ₐ[ℚ] Kb ⊗[ℚ] ℚ_[p]) hfa
    rw [_root_.map_zero] at h'
    rw [Polynomial.eval₂_map, ← h']
    change _ = (Algebra.TensorProduct.includeLeft : Kb →ₐ[ℚ] Kb ⊗[ℚ] ℚ_[p]).toRingHom _
    rw [Polynomial.hom_eval₂]
    exact congrArg (fun g ↦ Polynomial.eval₂ g _ f) (RingHom.ext_rat _ _)

/-- **`Fˣ` is `q`-divisible** for the fixed field `F = L · ι(K_S)` of `ker (G_L → G_S)` and a
prime `q ∈ S`. J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
Springer, 2008, Corollary 10.11.6. -/
theorem exists_pow_eq_of_fixed_ker_decompHomS (hp : p ∈ S)
    (hL : Function.Surjective (Algebra.TensorProduct.productMap
      (algebraMap ℚ_[p] L).toRatAlgHom (algebraMap K L).toRatAlgHom))
    {q : ℕ} (hq : q.Prime) (hqS : q ∈ S) (x : AlgebraicClosure L)
    (hx : ∀ σ : Gal(AlgebraicClosure L/L),
      σ ∈ (decompHomS ι S : Field.absoluteGaloisGroup L →* GalS K Kb S).ker → σ x = x) :
    ∃ y : AlgebraicClosure L,
      (∀ σ : Gal(AlgebraicClosure L/L),
      σ ∈ (decompHomS ι S : Field.absoluteGaloisGroup L →* GalS K Kb S).ker → σ y = y) ∧
        y ^ q = x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, fun (σ : Gal(AlgebraicClosure L/L)) _ ↦ _root_.map_zero σ, zero_pow hq.ne_zero⟩
  obtain ⟨t, ht, rfl⟩ := exists_placeMap_eq ι hL x hx
  obtain ⟨f, hf, hfT⟩ := exists_isUnit_eval₂_map_eq _ (placeMap K Kb p L ι).toRingHom t
    (isIntegralElem_tensor K t) hx0
  have hfix : ∀ σ ∈ ramKernel K Kb S, tensorGal K ℚ_[p] σ (f.eval₂
      (Algebra.TensorProduct.includeRight : ℚ_[p] →ₐ[ℚ] Kb ⊗[ℚ] ℚ_[p]).toRingHom t) =
      f.eval₂ (Algebra.TensorProduct.includeRight : ℚ_[p] →ₐ[ℚ] Kb ⊗[ℚ] ℚ_[p]).toRingHom t := by
    intro σ hσ
    refine (Polynomial.hom_eval₂ f _ (tensorGal K ℚ_[p] σ : _ ≃ₐ[ℚ] _).toRingEquiv.toRingHom
      t).trans ?_
    refine congrArg₂ (fun g s ↦ Polynomial.eval₂ g s f) (RingHom.ext fun b ↦ ?_) (ht σ hσ)
    exact (tensorGal_tmul K ℚ_[p] σ 1 b).trans (congrArg (· ⊗ₜ[ℚ] b) (map_one σ))
  obtain ⟨v, hv, hvq⟩ := exists_pow_eq_tensor_padic_of_fixed K Kb S p hp hq hqS _ hf hfix
  refine ⟨placeMap K Kb p L ι v, fun σ hσ ↦ ?_, ?_⟩
  · rw [← placeMap_tensorGal, hv _ ((mem_ker_decompHomS_iff ι σ).1 hσ)]
  · rw [← map_pow, hvq]
    exact hfT

variable (S) in
/-- The kernel of `G_L → G_S`, as a subgroup of `Gal(Lˢ/L)`. -/
private noncomputable def kerSep : Subgroup (AbsoluteGaloisGroup L) :=
  (decompHomS ι S : Field.absoluteGaloisGroup L →* GalS K Kb S).ker.comap
    ((absoluteGaloisGroupRestrictEquiv L).symm : AbsoluteGaloisGroup L →* _)

omit [NumberField K] [CharZero Kb] [CharZero L] in
private theorem restrict_mem_kerSep_iff (σ : Field.absoluteGaloisGroup L) :
    absoluteGaloisGroupRestrictEquiv L σ ∈ kerSep S ι ↔
      σ ∈ (decompHomS ι S : Field.absoluteGaloisGroup L →* GalS K Kb S).ker := by
  change (absoluteGaloisGroupRestrictEquiv L).symm (absoluteGaloisGroupRestrictEquiv L σ) ∈
    (decompHomS ι S : Field.absoluteGaloisGroup L →* GalS K Kb S).ker ↔ _
  rw [ContinuousMulEquiv.symm_apply_apply]

private theorem isDivisibleAt_kerSep (hp : p ∈ S)
    (hL : Function.Surjective (Algebra.TensorProduct.productMap
      (algebraMap ℚ_[p] L).toRatAlgHom (algebraMap K L).toRatAlgHom))
    {q : ℕ} (hq : q.Prime) (hqS : q ∈ S) : IsDivisibleAt L (kerSep S ι) q where
  smul_kummerCoeff := by
    rintro ⟨g, hg⟩ x
    obtain ⟨j, hj⟩ := exists_addEquiv_fixedPoints_ramKernel_kummerCoeff K Kb S hq.ne_zero
      (fun q' hq' hd ↦ (Nat.prime_dvd_prime_iff_eq hq' hq).1 hd ▸ hqS) ι
    obtain ⟨c, rfl⟩ := j.surjective x
    have h := hj ((absoluteGaloisGroupRestrictEquiv L).symm g) c
    rw [ContinuousMulEquiv.apply_symm_apply] at h
    refine h.symm.trans (congrArg j ?_)
    have hg' : decompHomS ι S ((absoluteGaloisGroupRestrictEquiv L).symm g) = 1 := hg
    rw [hg', one_smul]
  exists_nsmul_eq := by
    intro u hu
    obtain ⟨y, hy, hyq⟩ := exists_pow_eq_of_fixed_ker_decompHomS ι hp hL hq hqS
      ((u.toMul : SeparableClosure L) : AlgebraicClosure L) fun σ hσ ↦ by
        have h := hu ⟨absoluteGaloisGroupRestrictEquiv L σ, (restrict_mem_kerSep_iff ι σ).2 hσ⟩
        have h' := congrArg (fun z : UnitsCoeff L ↦
          ((z.toMul : SeparableClosure L) : AlgebraicClosure L)) h
        exact (coe_absoluteGaloisGroupRestrictEquiv_apply L σ _).symm.trans h'
    let z : SeparableClosure L :=
      ⟨y, mem_separableClosure_iff.2 (Algebra.IsSeparable.isSeparable L y)⟩
    have hzq : z ^ q = (u.toMul : SeparableClosure L) := Subtype.ext hyq
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, zero_pow hq.ne_zero] at hzq
      exact u.toMul.ne_zero hzq.symm
    refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_, Additive.toMul.injective (Units.ext hzq)⟩
    rintro ⟨g, hg⟩
    refine Additive.toMul.injective (Units.ext (Subtype.ext ?_))
    obtain ⟨σ, rfl⟩ := (absoluteGaloisGroupRestrictEquiv L).surjective g
    exact (coe_absoluteGaloisGroupRestrictEquiv_apply L σ z).trans
      (hy σ ((restrict_mem_kerSep_iff ι σ).1 hg))

open TauCeti.ContinuousCohomology in
/-- **The kernel of `G_L → G_S` is acyclic for finite trivial modules supported on `S`.** Let `L`
be the completion of `K` at a place above `p ∈ S` (`hL`: `ℚ_p ⊗_ℚ K → L` is onto), and `M` a finite
trivial module over `N = ker (G_L → G_S)` whose order has its prime factors in `S`. Then
`Hⁱ(N, M) = 0` for all `i ≥ 1`. -/
theorem subsingleton_continuousCohomology_ker_decompHomS [FiniteDimensional ℚ_[p] L] (hp : p ∈ S)
    (hL : Function.Surjective (Algebra.TensorProduct.productMap
      (algebraMap ℚ_[p] L).toRatAlgHom (algebraMap K L).toRatAlgHom))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (decompHomS ι S : Field.absoluteGaloisGroup L →* GalS K Kb S).ker M]
    [Finite M]
    (htriv : ∀ (g : (decompHomS ι S : Field.absoluteGaloisGroup L →* GalS K Kb S).ker) (m : M),
      g • m = m)
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (i : ℕ) :
    Subsingleton (continuousCohomology (i + 1) (ofDiscreteModule ℤ
      (decompHomS ι S : Field.absoluteGaloisGroup L →* GalS K Kb S).ker M)) := by
  let := finiteExtensionValuativeRel ℚ_[p] L
  let := finiteExtensionNormedFieldTopology ℚ_[p] L
  have := finiteExtension_isNonarchimedeanLocalField ℚ_[p] L
  have hN : IsClosed ((decompHomS ι S : Field.absoluteGaloisGroup L →* GalS K Kb S).ker :
      Set (Field.absoluteGaloisGroup L)) :=
    isClosed_singleton.preimage (decompHomS ι S).continuous
  let H := kerSep S ι
  have hH : IsClosed (H : Set (AbsoluteGaloisGroup L)) :=
    hN.preimage (absoluteGaloisGroupRestrictEquiv L).symm.continuous
  let : DistribMulAction H M :=
    { smul _ m := m
      one_smul _ := rfl
      mul_smul _ _ _ := rfl
      smul_zero _ := rfl
      smul_add _ _ _ := rfl }
  have : ContinuousSMul H M := ⟨continuous_snd⟩
  have hv := subsingleton_continuousCohomology_of_divisible hH M (fun _ _ ↦ rfl)
    (fun q hq hd ↦ isDivisibleAt_kerSep ι hp hL hq (hS q hq hd)) i
  let r := absoluteGaloisGroupRestrictEquiv L
  have hr (g : (decompHomS ι S : Field.absoluteGaloisGroup L →* GalS K Kb S).ker) : r g.1 ∈ H :=
    (restrict_mem_kerSep_iff ι g.1).2 g.2
  let e : (decompHomS ι S : Field.absoluteGaloisGroup L →* GalS K Kb S).ker ≃ₜ* H :=
    { toFun g := ⟨r g.1, hr g⟩
      invFun h := ⟨r.symm h, h.2⟩
      left_inv g := Subtype.ext (r.symm_apply_apply _)
      right_inv h := Subtype.ext (r.apply_symm_apply _)
      map_mul' a b := Subtype.ext (map_mul r _ _)
      continuous_toFun := Continuous.subtype_mk (r.continuous.comp continuous_subtype_val) hr
      continuous_invFun :=
        Continuous.subtype_mk (r.symm.continuous.comp continuous_subtype_val) fun h ↦ h.2 }
  exact subsingleton_continuousCohomology_ofDiscreteModule_of_continuousMulEquiv
    e (LinearEquiv.refl ℤ M) (fun g m ↦ (htriv g m).symm) (i + 1)

end Kernel

end SectionConjecture.Standard
