import SectionConjecture.Standard.IdeleClassDivisibility.NormComponent
import SectionConjecture.Standard.IdeleClassDivisibility.RadicalUnramified
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.NormIndex

/-!
# Local `p`-th roots at one of two places

Let `K` be a number field containing the `p`-th roots of unity and `S ∋ p` a finite set of primes.
For two different places `v₁`, `v₂` of `K` above `S`, at one of them every element of `K_{v_i}ˣ` is
a product of a `p`-th power and the `p`-th power of an element of `K_S`
(`localPowers_eq_top_or`).

This is the core of the proof that the idèle class group `C_S(K_S)` is `p`-divisible
(Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed., Theorem 10.11.5). Otherwise,
the Hilbert symbol gives elements `x_i ∈ K_{v_i}ˣ`, not `p`-th powers, orthogonal to these products.
By class field theory the idèle `(x₁, x₂)` is `e z^p u` with `e ∈ Kˣ` and a unit `u` outside `S`,
and `L = K(e^{1/p})` is unramified outside `S`. Choose `y₁` with `(y₁, x₁) ≠ 0` and `y₂` such that
the idèle `(y₁, y₂)` is a norm from `L`. Then `y₁` is a norm from `L` at `v₁` times an element
orthogonal to `x₁`, and `(y₁, x₁) = 0`, a contradiction.
-/

noncomputable section

namespace SectionConjecture.Standard

open IsDedekindDomain HeightOneSpectrum NumberField IntermediateField PartI TauCeti
  TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension

variable {K : Type} [Field K] [NumberField K] {S : Finset ℕ} {p : ℕ} [hp : Fact p.Prime]
  {ζ : K} (hζ : IsPrimitiveRoot ζ p) {v : HeightOneSpectrum (𝓞 K)}

/-- If a `p`-th root of `e ∈ Kˣ` is fixed by the absolute Galois group of `K_v`, then `e` is a
`p`-th power in `K_v`. -/
theorem mem_powerSubgroup_of_forall_apply_eq
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {ε : SeparableClosure K} {e : Kˣ} (hε : ε ^ p = algebraMap K _ (e : K))
    (h : ∀ g : AbsoluteGaloisGroup (v.adicCompletion K), g (τ ε) = τ ε) :
    Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom e ∈
      powerSubgroup (v.adicCompletion K)ˣ p := by
  have h1 : τ ε ∈
      (⊥ : IntermediateField (v.adicCompletion K) (SeparableClosure (v.adicCompletion K))) := by
    rw [← InfiniteGalois.fixedField_bot, IntermediateField.mem_fixedField_iff]
    exact fun g _ ↦ h g
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.1 h1
  have hbp : b ^ p = algebraMap K (v.adicCompletion K) e := by
    apply (algebraMap (v.adicCompletion K) (SeparableClosure (v.adicCompletion K))).injective
    rw [map_pow, hb, ← map_pow, hε, AlgHom.commutes]
    exact IsScalarTower.algebraMap_apply K (v.adicCompletion K) _ _
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.out.ne_zero, eq_comm, map_eq_zero] at hbp
    exact e.ne_zero hbp
  exact (mem_powerSubgroup_iff _).2 ⟨Units.mk0 b hb0, Units.ext hbp⟩

/-- The local Artin symbol at `v` of the extension `L = K(ε)`, `ε^p = e ∈ Kˣ`, of prime degree is
surjective if `e` is not a `p`-th power in `K_v`. -/
theorem localArtinAt_surjective_of_notMem_powerSubgroup {ε : SeparableClosure K}
    [NumberField K⟮ε⟯] [IsGalois K K⟮ε⟯] (hcard : Nat.card Gal(K⟮ε⟯/K) = p) {e : Kˣ}
    (hε : ε ^ p = algebraMap K _ (e : K))
    (he : Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom e ∉
      powerSubgroup (v.adicCompletion K)ˣ p) (hζ : IsPrimitiveRoot ζ p) :
    Function.Surjective (localArtinAt K K⟮ε⟯ v) := by
  have : Fact (Nat.card Gal(K⟮ε⟯/K)).Prime := ⟨hcard ▸ hp.out⟩
  have hcyc : IsCyclic Gal(K⟮ε⟯/K) := isCyclic_of_prime_card hcard
  let R : Subgroup Gal(K⟮ε⟯/K) := (localArtinAt K K⟮ε⟯ v).range.comap Abelianization.of
  rcases R.eq_bot_or_eq_top_of_prime_card with hR | hR
  · refine absurd ?_ he
    obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 K⟮ε⟯) v
    have : w.asIdeal.LiesOver v.asIdeal := by
      rw [← hw]
      infer_instance
    have hs : algebraMap K⟮ε⟯ (w.adicCompletion K⟮ε⟯) (AdjoinSimple.gen K ε) ^ p =
        algebraMap (v.adicCompletion K) (w.adicCompletion K⟮ε⟯)
          (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom e :
            (v.adicCompletion K)ˣ) := by
      have h1 : AdjoinSimple.gen K ε ^ p = algebraMap K K⟮ε⟯ e := Subtype.ext hε
      rw [← map_pow, h1]
      change algebraMap K⟮ε⟯ (w.adicCompletion K⟮ε⟯) (algebraMap K K⟮ε⟯ e) =
        algebraMap (v.adicCompletion K) (w.adicCompletion K⟮ε⟯)
          (algebraMap K (v.adicCompletion K) e)
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    refine (isPrimitiveRoot_adicCompletion hζ).mem_powerSubgroup_of_normGroup_eq_top hs
      (eq_top_iff.2 fun x _ ↦ ?_)
    rw [← localArtinAt_eq_one_iff_mem_normGroup v w]
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (localArtinAt K K⟮ε⟯ v x)
    have hσR : σ ∈ R := ⟨x, hσ.symm⟩
    rw [hR, Subgroup.mem_bot] at hσR
    rw [← hσ, hσR]
    rfl
  · intro c
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective c
    have hσR : σ ∈ R := hR ▸ Subgroup.mem_top σ
    exact hσR

/-- An idèle with two nontrivial components whose local Artin symbols cancel is a norm. -/
theorem mk_mem_range_norm_of_localArtinAt_mul_eq_one (L : IntermediateField K (SeparableClosure K))
    [NumberField L] [IsGalois K L] {v₁ v₂ : HeightOneSpectrum (𝓞 K)}
    {y₁ : (v₁.adicCompletion K)ˣ} {y₂ : (v₂.adicCompletion K)ˣ}
    (h : localArtinAt K L v₁ y₁ * localArtinAt K L v₂ y₂ = 1) :
    ((IdeleGroup.ofAdicCompletion (𝓞 K) K v₁ y₁ * IdeleGroup.ofAdicCompletion (𝓞 K) K v₂ y₂ :
      IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K) ∈ (ideleClassNormMap K L :
      IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range := by
  rw [← globalArtinMap_eq_zero_iff K L L.val]
  have h1 := (globalArtinMap K L L.val).map_add
    (.ofMul (IdeleGroup.ofAdicCompletion (𝓞 K) K v₁ y₁ : IdeleClassGroup (𝓞 K) K))
    (.ofMul (IdeleGroup.ofAdicCompletion (𝓞 K) K v₂ y₂ : IdeleClassGroup (𝓞 K) K))
  rw [globalArtinMap_local, globalArtinMap_local] at h1
  exact h1.trans (congrArg Additive.ofMul h)

include hζ in
/-- **Local `p`-th roots at one of two places.** Let `v₁ ≠ v₂` be places of `K` above `S ∋ p`, and
suppose that `K` contains the `p`-th roots of unity. Then for `i = 1` or `i = 2` every element of
`K_{v_i}ˣ` is of the form `τ_i(β)^p z^p` with `β` in the maximal extension of `K` unramified outside
`S` and `z ∈ K_{v_i}ˣ`. -/
theorem localPowers_eq_top_or (hpS : p ∈ S) {v₁ v₂ : HeightOneSpectrum (𝓞 K)} (hne : v₁ ≠ v₂)
    (hv₁ : v₁ ∈ placesAboveS K S) (hv₂ : v₂ ∈ placesAboveS K S)
    (τ₁ : SeparableClosure K →ₐ[K] SeparableClosure (v₁.adicCompletion K))
    (τ₂ : SeparableClosure K →ₐ[K] SeparableClosure (v₂.adicCompletion K)) :
    localPowers S p τ₁ = ⊤ ∨ localPowers S p τ₂ = ⊤ := by
  by_contra! hB
  obtain ⟨x₁, hx₁, ho₁⟩ := exists_orthogonal (isPrimitiveRoot_adicCompletion hζ)
    isUnit_natCast_adicCompletion (powerSubgroup_le_localPowers S p τ₁) hB.1
  obtain ⟨x₂, hx₂, ho₂⟩ := exists_orthogonal (isPrimitiveRoot_adicCompletion hζ)
    isUnit_natCast_adicCompletion (powerSubgroup_le_localPowers S p τ₂) hB.2
  obtain ⟨y₁, hy₁⟩ := exists_cup_kummerClass_ne_zero (isPrimitiveRoot_adicCompletion hζ)
    isUnit_natCast_adicCompletion hx₁
  obtain ⟨e, z, u, hX⟩ := exists_eq_mul_pow_mul_of_orthogonal (S := S) hζ (τ₁ := τ₁) (τ₂ := τ₂)
    ho₁ ho₂
  -- the components of `e`
  have hcomp (v : HeightOneSpectrum (𝓞 K)) := congrArg v.ideleFiniteCoord hX
  simp only [map_mul, map_pow, ideleFiniteCoord_unitEmbedding] at hcomp
  have hu := (mem_unitsOutsideAt_iff S K K u.1).1 u.2
  have hu1 (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ placesAboveS K S) :
      v.ideleFiniteCoord u.1 = 1 :=
    Units.ext (((adeleProjection_eq_one_iff S K u.1).1 hu.2).2 v hv)
  have he₁ : x₁ = Units.map (algebraMap K (v₁.adicCompletion K)).toMonoidHom e *
      v₁.ideleFiniteCoord z ^ p := by
    have h := hcomp v₁
    rwa [ideleFiniteCoord_ofAdicCompletion_self, ideleFiniteCoord_ofAdicCompletion_of_ne v₁ hne,
      hu1 v₁ hv₁, mul_one, mul_one] at h
  have he₂ : x₂ = Units.map (algebraMap K (v₂.adicCompletion K)).toMonoidHom e *
      v₂.ideleFiniteCoord z ^ p := by
    have h := hcomp v₂
    rwa [ideleFiniteCoord_ofAdicCompletion_self,
      ideleFiniteCoord_ofAdicCompletion_of_ne v₂ hne.symm, hu1 v₂ hv₂, one_mul, mul_one] at h
  have hpow {F : Type} [Field F] (a : Fˣ) : a ^ p ∈ powerSubgroup Fˣ p :=
    (mem_powerSubgroup_iff _).2 ⟨a, rfl⟩
  have hen₁ : Units.map (algebraMap K (v₁.adicCompletion K)).toMonoidHom e ∉
      powerSubgroup (v₁.adicCompletion K)ˣ p := fun h ↦ hx₁ (he₁ ▸ mul_mem h (hpow _))
  have hen₂ : Units.map (algebraMap K (v₂.adicCompletion K)).toMonoidHom e ∉
      powerSubgroup (v₂.adicCompletion K)ˣ p := fun h ↦ hx₂ (he₂ ▸ mul_mem h (hpow _))
  -- the radical extension
  have : NeZero ((p : ℕ) : SeparableClosure K) := ⟨Nat.cast_ne_zero.2 hp.out.ne_zero⟩
  obtain ⟨ε, hε⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K (SeparableClosure K) (e : K)) p
  have hG : IsGalois K K⟮ε⟯ := isGalois_adjoin_of_pow_eq hζ hε
  have : FiniteDimensional K K⟮ε⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have : NumberField K⟮ε⟯ := NumberField.of_module_finite K _
  have hL : ramKernel K (SeparableClosure K) S ≤ K⟮ε⟯.fixingSubgroup := by
    refine ramKernel_le_fixingSubgroup_adjoin S hζ hpS hε fun v hv ↦ ?_
    obtain ⟨c, hc⟩ := exists_valuation_eq_adicCompletion (v.ideleFiniteCoord z)
    refine ⟨c, ?_⟩
    have h := hcomp v
    rw [ideleFiniteCoord_ofAdicCompletion_of_ne v (fun h ↦ hv (h ▸ hv₁)),
      ideleFiniteCoord_ofAdicCompletion_of_ne v (fun h ↦ hv (h ▸ hv₂)), mul_one] at h
    have h1 := congrArg (fun t : (v.adicCompletion K)ˣ ↦ Valued.v (t : v.adicCompletion K)) h
    have hu2 : Valued.v (v.ideleFiniteCoord u.1 : v.adicCompletion K) = 1 :=
      mem_sIdeles_iff.1 hu.1 v hv
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hu2, mul_one,
      Units.val_one, map_one] at h1
    rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hc, h1]
    congr 1
    exact (valuedAdicCompletion_eq_valuation' v (e : K)).symm
  obtain ⟨h, hh⟩ : ∃ h : AbsoluteGaloisGroup (v₁.adicCompletion K), h (τ₁ ε) ≠ τ₁ ε := by
    by_contra! h
    exact hen₁ (mem_powerSubgroup_of_forall_apply_eq τ₁ hε h)
  have hcard : Nat.card Gal(K⟮ε⟯/K) = p := by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    obtain ⟨-, -, hdvd, -⟩ := exists_forall_mem_zpowers_apply_eq hζ
      (s := AdjoinSimple.gen K ε) (b := (e : K)) (Subtype.ext hε)
      (IntermediateField.adjoin_adjoinSimple_gen_eq_top ε)
    rw [IsGalois.card_aut_eq_finrank]
    refine ((Nat.dvd_prime hp.out).1 hdvd).resolve_left fun h1 ↦ hh ?_
    have h2 : ε ∈ (⊥ : IntermediateField K (SeparableClosure K)) := by
      rw [← IntermediateField.finrank_eq_one_iff.1 h1]
      exact mem_adjoin_simple_self K ε
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 h2
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K (v₁.adicCompletion K)]
    exact h.commutes _
  -- the idèle `(y₁, y₂)` with trivial Artin symbol
  obtain ⟨y₂, hy₂⟩ := localArtinAt_surjective_of_notMem_powerSubgroup hcard hε hen₂ hζ
    (localArtinAt K K⟮ε⟯ v₁ y₁)⁻¹
  let j : IdeleGroup (𝓞 K) K :=
    IdeleGroup.ofAdicCompletion (𝓞 K) K v₁ y₁ * IdeleGroup.ofAdicCompletion (𝓞 K) K v₂ y₂
  have hj : j ∈ sIdeles K (placesAboveS K S) := by
    refine mem_sIdeles_iff.2 fun w hw ↦ ?_
    have hw' : w ∉ placesAboveS K S := hw
    rw [map_mul, ideleFiniteCoord_ofAdicCompletion_of_ne w (fun h ↦ hw' (h ▸ hv₁)),
      ideleFiniteCoord_ofAdicCompletion_of_ne w (fun h ↦ hw' (h ▸ hv₂)), mul_one, Units.val_one,
      map_one]
  have hjn : (j : IdeleClassGroup (𝓞 K) K) ∈ (ideleClassNormMap K K⟮ε⟯ :
      IdeleClassGroup (𝓞 K⟮ε⟯) K⟮ε⟯ →* IdeleClassGroup (𝓞 K) K).range :=
    mk_mem_range_norm_of_localArtinAt_mul_eq_one K⟮ε⟯ (by rw [hy₂, mul_inv_cancel])
  have : FiniteDimensional (v₁.adicCompletion K) (v₁.adicCompletion K)⟮τ₁ ε⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  obtain ⟨y, hy, b, hb, hyb⟩ := exists_eq_mul_of_mem_range_norm τ₁ hpS hv₁ hL
    (exists_lift_of_apply_ne τ₁ hcard hh) hj hjn
  have hjv : v₁.ideleFiniteCoord j = y₁ := by
    rw [map_mul, ideleFiniteCoord_ofAdicCompletion_self,
      ideleFiniteCoord_ofAdicCompletion_of_ne v₁ hne, mul_one]
  apply hy₁
  rw [← hjv, hyb, kummerClass_mul, map_add, LinearMap.add_apply, ho₁ b hb, add_zero, he₁,
    kummerClass_mul, (kummerClass_eq_zero_iff _ _).2 (hpow _), add_zero]
  refine (cup_kummerClass_eq_zero_iff_mem_normGroup (isPrimitiveRoot_adicCompletion hζ)
    isUnit_natCast_adicCompletion y _ (s := AdjoinSimple.gen _ (τ₁ ε)) (Subtype.ext ?_)
    (IntermediateField.adjoin_adjoinSimple_gen_eq_top _)).2 hy
  change τ₁ ε ^ p = _
  rw [← map_pow, hε, AlgHom.commutes]
  exact IsScalarTower.algebraMap_apply K (v₁.adicCompletion K) _ _

end SectionConjecture.Standard
