import SectionConjecture.Standard.FiniteRamification
import SectionConjecture.Standard.ValuationInertia
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import TauCeti.NumberTheory.LocalField.Unramified.ZHat
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.ZMod

/-! # Local inertia, global ramification and finite unramified quotients -/

noncomputable section

open TauCeti TauCeti.LocalFieldsRamification
open CategoryTheory ValuativeRel IntermediateField
open scoped Topology

namespace SectionConjecture.Standard.BrauerSupport

variable {L Lb : Type} [Field L] [Field Lb] [Algebra L Lb] [IsAlgClosure L Lb]
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [Algebra L F]

open IsLocalRing

section Integral

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma nonunit_of_mem_maximal {a : 𝒪[K]} (ha : a ∈ maximalIdeal 𝒪[K]) :
    (a : K) = 0 ∨ (a : K)⁻¹ ∉ 𝒪[K] := by
  refine or_iff_not_imp_left.mpr fun h hi ↦ ?_
  have hu : IsUnit a := .of_mul_eq_one ⟨_, hi⟩ (Subtype.ext (mul_inv_cancel₀ h))
  exact notMem_maximalIdeal.mpr hu ha

private lemma integral_finite_iff (E : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [ValuativeRel E] [ValuativeExtension K E] (x : E) :
    IsIntegral 𝒪[K] (x : AlgebraicClosure K) ↔ x ∈ 𝒪[E] := by
  rw [integerRing_eq_integralClosure K E, Subalgebra.mem_toSubring, mem_integralClosure_iff]
  exact isIntegral_algHom_iff (E.val.restrictScalars 𝒪[K]) Subtype.val_injective

/-- The extension of the valuation ring of a local field to its algebraic closure, using
the integral description to avoid choosing a topology on the algebraic closure. -/
private def algebraicIntegers [CharZero K] : ValuationSubring (AlgebraicClosure K) where
  toSubring := (integralClosure 𝒪[K] (AlgebraicClosure K)).toSubring
  mem_or_inv_mem' x := by
    let E : IntermediateField K (AlgebraicClosure K) :=
      (FiniteGaloisIntermediateField.adjoin K {x}).toIntermediateField
    let y : E := ⟨x, FiniteGaloisIntermediateField.subset_adjoin K {x} rfl⟩
    let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) E
    have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) E
    change x ∈ integralClosure 𝒪[K] (AlgebraicClosure K) ∨
      x⁻¹ ∈ integralClosure 𝒪[K] (AlgebraicClosure K)
    rw [mem_integralClosure_iff, mem_integralClosure_iff]
    exact ((valuation E).valuationSubring.mem_or_inv_mem y).imp
      (integral_finite_iff K E y).mpr (integral_finite_iff K E (y⁻¹)).mpr

variable [CharZero K]

private lemma mem_algebraicIntegers {x : AlgebraicClosure K} :
    x ∈ algebraicIntegers K ↔ IsIntegral 𝒪[K] x :=
  mem_integralClosure_iff _ _

private lemma inertia_moves_by_nonunit {σ : Gal(AlgebraicClosure K/K)}
    (hσ : σ ∈ TauCeti.inertiaSubgroup K) {x : AlgebraicClosure K}
    (hx : x ∈ algebraicIntegers K) : σ x - x ∈ (algebraicIntegers K).nonunits := by
  let E : IntermediateField K (AlgebraicClosure K) :=
    (FiniteGaloisIntermediateField.adjoin K {x}).toIntermediateField
  let y : E := ⟨x, FiniteGaloisIntermediateField.subset_adjoin K {x} rfl⟩
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) E
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) E
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) E
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) E
  let τ := AlgEquiv.restrictNormal σ E
  have hτ : τ ∈ lowerRamificationGroup K E 0 := restrictNormal_mem_lowerRamificationGroup_zero E hσ
  rw [lowerRamificationGroup_zero, Ideal.mem_inertia] at hτ
  let a : 𝒪[E] := ⟨y, (integral_finite_iff K E y).mp ((mem_algebraicIntegers K).mp hx)⟩
  let b := τ • a - a
  have he : ((b : E) : AlgebraicClosure K) = σ x - x := by
    change (((τ • a : 𝒪[E]) : E) : AlgebraicClosure K) - x = _
    rw [AlgEquiv.coe_smul_integerRing, AlgEquiv.restrictNormal_apply]
  rw [← he, ValuationSubring.mem_nonunits_iff_or, mem_algebraicIntegers]
  rcases nonunit_of_mem_maximal E (hτ a) with hb | hb
  · exact Or.inl (congrArg (fun z : E ↦ (z : AlgebraicClosure K)) hb)
  · exact Or.inr fun hi ↦ hb ((integral_finite_iff K E (b : E)⁻¹).mp hi)

end Integral

omit [IsAlgClosure L Lb] in
private lemma residueChar_comap (ι : Lb →ₐ[L] AlgebraicClosure F)
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[F] p] :
    ringChar (ResidueField ((algebraicIntegers F).comap ι.toRingHom)) = p := by
  let W := (algebraicIntegers F).comap ι.toRingHom
  apply CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime)
  rw [← map_natCast (residue W), residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
  change (p : Lb) ∈ W.nonunits
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap,
    map_inv₀, map_natCast, mem_algebraicIntegers]
  right
  intro hi
  have h : IsIntegral 𝒪[F] ((p : F)⁻¹) := by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom 𝒪[F] F (AlgebraicClosure F))
      (algebraMap F (AlgebraicClosure F)).injective).mp
    rwa [map_inv₀, map_natCast]
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  have h0 : (p : 𝒪[F]) ∈ maximalIdeal 𝒪[F] :=
    (residue_eq_zero_iff _).mp (by rw [map_natCast, CharP.cast_eq_zero])
  have hn := (nonunit_of_mem_maximal F h0).resolve_left (by
    change (p : F) ≠ 0
    exact_mod_cast (Fact.out : p.Prime).ne_zero)
  exact hn (show (p : F)⁻¹ ∈ 𝒪[F] from hb ▸ b.property)

/-- The local inertia subgroup maps to the ramification kernel away from the listed
residue characteristics. -/
theorem decomp_inertia_le_ramKernel (ι : Lb →ₐ[L] AlgebraicClosure F)
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[F] p] {S : Set ℕ} (hp : p ∉ S)
    {σ : Field.absoluteGaloisGroup F} (hσ : σ ∈ TauCeti.inertiaSubgroup F) :
    decompHom ι σ ∈ PartI.ramKernel L Lb S := by
  let W := (algebraicIntegers F).comap ι.toRingHom
  have hd : decompHom ι σ ∈ W.decompositionSubgroup L := by
    apply InertiaFieldUnramified.mem_decompositionSubgroup_of_forall_iff
    intro x
    change ι (decompHom ι σ x) ∈ algebraicIntegers F ↔ ι x ∈ algebraicIntegers F
    rw [decompHom_spec, mem_algebraicIntegers, mem_algebraicIntegers]
    exact isIntegral_algHom_iff
      ((show Gal(AlgebraicClosure F/F) from σ).toAlgHom.restrictScalars 𝒪[F])
      (show Gal(AlgebraicClosure F/F) from σ).injective
  apply Subgroup.le_topologicalClosure
  apply Subgroup.subset_normalClosure
  refine ⟨W, ?_, ⟨decompHom ι σ, hd⟩, (mem_inertiaSubgroup_iff_sub_mem_nonunits _).mpr ?_, rfl⟩
  · rwa [residueChar_comap (p := p) ι]
  intro a
  have hz := inertia_moves_by_nonunit F hσ (x := ι a) a.2
  rw [ValuationSubring.mem_nonunits_iff_or] at hz ⊢
  change decompHom ι σ a - (a : Lb) = 0 ∨
    ι (decompHom ι σ a - (a : Lb))⁻¹ ∉ algebraicIntegers F
  rw [← map_eq_zero_iff ι ι.injective, map_inv₀, map_sub, decompHom_spec]
  exact hz

end SectionConjecture.Standard.BrauerSupport

open TauCeti

namespace SectionConjecture.Standard.BrauerSupport

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

open Multiplicative

private theorem toZMod_surj (m : ℕ+) :
    Function.Surjective (zHat.lift (ofAdd 1) : zHat.{0} →ₜ* Multiplicative (ZMod m)) := by
  intro x
  refine ⟨zHat.gen ^ x.toAdd.val, ?_⟩
  rw [map_pow, zHat.lift_gen]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- Every finite quotient of the local Galois group killing inertia is detected on some
finite unramified layer. We can choose a cyclic quotient of any multiple of that degree,
with compatible reduction to the detecting layer. -/
theorem exists_unramified_cyclic (U : OpenNormalSubgroup (Field.absoluteGaloisGroup F))
    (hU : TauCeti.inertiaSubgroup F ≤ U.toSubgroup) (n : ℕ) [NeZero n] :
    ∃ (d : ℕ) (_ : NeZero d)
      (χ : Field.absoluteGaloisGroup F →ₜ* Multiplicative (ZMod (d * n))),
      Function.Surjective χ ∧ ∀ g h, (ZMod.cast (χ g).toAdd : ZMod d) =
        ZMod.cast (χ h).toAdd → (g : Field.absoluteGaloisGroup F ⧸ U.toSubgroup) = h := by
  let e : unramifiedQuotient F ≃ₜ* zHat.{0} := (quotientInertiaSubgroupEquiv F).trans
    (maximalUnramifiedGaloisGroupEquivZHat F (AlgebraicClosure F))
  let p : Field.absoluteGaloisGroup F →ₜ* zHat.{0} :=
    ⟨e.toMulEquiv.toMonoidHom.comp (unramifiedDegree F),
      e.continuous.comp (continuous_unramifiedDegree F)⟩
  have hp : Function.Surjective p := e.surjective.comp (unramifiedDegree_surjective F)
  have hopen : IsOpenMap p := e.toHomeomorph.isOpenMap.comp QuotientGroup.isOpenMap_coe
  have hker : p.toMonoidHom.ker ≤ U.toSubgroup := by
    intro g hg
    apply hU
    rw [← unramifiedDegree_eq_one_iff]
    exact e.injective (show e (unramifiedDegree F g) = e 1 by rw [map_one]; exact hg)
  let V : OpenNormalSubgroup zHat.{0} :=
    { toSubgroup := U.toSubgroup.map p.toMonoidHom
      isOpen' := hopen _ U.isOpen }
  obtain ⟨d, ψ, hψ⟩ := zHat.exists_monoidHom_mk_eq_toZMod V
  let m : ℕ+ := ⟨(d : ℕ) * n, Nat.mul_pos d.pos (NeZero.pos n)⟩
  let χ₀ : zHat.{0} →ₜ* Multiplicative (ZMod m) := zHat.lift (ofAdd 1)
  refine ⟨d, inferInstance, χ₀.comp p, (toZMod_surj m).comp hp, ?_⟩
  intro g h hgh
  change (ZMod.cast (zHat.toZMod m (Additive.ofMul (p g))) : ZMod d) =
    ZMod.cast (zHat.toZMod m (Additive.ofMul (p h))) at hgh
  have hd : (d : ℕ) ∣ m := dvd_mul_right _ _
  rw [zHat.cast_toZMod hd, zHat.cast_toZMod hd] at hgh
  have heq : (p g : zHat.{0} ⧸ V.toSubgroup) = p h :=
    (hψ (Additive.ofMul (p g))).trans ((congrArg (fun a ↦ ψ (ofAdd a)) hgh).trans
      (hψ (Additive.ofMul (p h))).symm)
  rw [QuotientGroup.eq_iff_div_mem]
  suffices g / h ∈ (U.toSubgroup.map p.toMonoidHom).comap p.toMonoidHom by
    rwa [Subgroup.comap_map_eq_self hker] at this
  change p (g / h) ∈ V.toSubgroup
  rw [map_div]
  exact QuotientGroup.eq_iff_div_mem.mp heq

end SectionConjecture.Standard.BrauerSupport
