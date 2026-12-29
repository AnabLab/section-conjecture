import TauCeti.AlgebraicGeometry.WeilDivisor.Action
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois

/-!
# The norm of divisors in a Galois extension of function fields

For a finite Galois extension `F/K` of function fields over `k`, the norm of a place `P` of `F`
is `f(P) [P ∩ K]` (H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Section 3.1
treats the conorm; the norm is its counterpart). It preserves degrees, its composition with the
conorm is the sum over the Galois group, and the norm of the divisor of `z` is the divisor of the
norm of `z`.
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.HasseNorm

open TauCeti TauCeti.AlgebraicGeometry Finset
open scoped TauCeti.AlgebraicGeometry.WeilDivisor

variable {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F] [Algebra K F]
  [IsScalarTower k K F] [FiniteDimensional K F]

variable (k K F) in
/-- The norm of divisors: a place `P` of `F` goes to `f(P) [P ∩ K]`. -/
noncomputable def divisorNorm : Divisor k F →+ Divisor k K :=
  Finsupp.liftAddHom fun P =>
    (zmultiplesHom (Divisor k K))
      (Place.relativeDegree k K P • WeilDivisor.ofPoint (P.restrict k K))

/-- The norm of a place is the place below it, multiplied by the residue degree. -/
@[simp]
theorem divisorNorm_ofPoint (P : Place k F) : divisorNorm k K F (WeilDivisor.ofPoint P) =
    Place.relativeDegree k K P • WeilDivisor.ofPoint (P.restrict k K) := by
  rw [divisorNorm, WeilDivisor.ofPoint, Finsupp.liftAddHom_apply_single]
  exact one_zsmul _

/-- Additive maps on divisors that agree on places are equal. -/
theorem divisor_hom_ext {X A : Type*} [AddCommGroup A] {f g : WeilDivisor X →+ A}
    (h : ∀ x, f (WeilDivisor.ofPoint x) = g (WeilDivisor.ofPoint x)) : f = g :=
  Finsupp.addHom_ext fun x n => by
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, h]

/-- The norm preserves degrees over `k`. -/
theorem degree_divisorNorm (D : Divisor k F) :
    Divisor.degree (divisorNorm k K F D) = Divisor.degree D := by
  refine DFunLike.congr_fun (f := Divisor.degree.comp (divisorNorm k K F)) (divisor_hom_ext ?_) D
  intro P
  rw [AddMonoidHom.comp_apply, divisorNorm_ofPoint, map_nsmul, Divisor.degree_ofPoint,
    Divisor.degree_ofPoint, Place.degree_eq_degree_restrict_mul_relativeDegree k K P, nsmul_eq_mul]
  push_cast
  ring

/-- Conjugate divisors have the same norm. -/
theorem divisorNorm_smul (σ : Gal(F/K)) (D : Divisor k F) :
    divisorNorm k K F (σ • D) = divisorNorm k K F D := by
  refine DFunLike.congr_fun
    (f := (divisorNorm k K F).comp (DistribSMul.toAddMonoidHom (Divisor k F) σ))
    (divisor_hom_ext fun P => ?_) D
  change divisorNorm k K F (σ • WeilDivisor.ofPoint P) = _
  rw [WeilDivisor.smul_ofPoint, divisorNorm_ofPoint, divisorNorm_ofPoint, Place.restrict_smul,
    Place.relativeDegree_smul]

/-- The Galois action preserves the degree of divisors. -/
theorem degree_smul (σ : Gal(F/K)) (D : Divisor k F) :
    Divisor.degree (σ • D) = Divisor.degree D := by
  rw [← degree_divisorNorm (K := K), divisorNorm_smul, degree_divisorNorm]

omit [FiniteDimensional K F] in
/-- The divisor of a conjugate function. -/
theorem smul_principal (hF : IsFunctionField k F) (σ : Gal(F/K)) (z : Fˣ) :
    σ • Divisor.principal hF z = Divisor.principal hF (Units.map (σ : F →* F) z) := by
  refine WeilDivisor.ext fun P => ?_
  rw [WeilDivisor.coeff_smul, Divisor.coeff_principal, Divisor.coeff_principal, Place.ord_smul]
  rfl

variable [IsGalois K F]

/-- The conorm of the norm is the sum of the conjugates. -/
theorem conorm_divisorNorm (D : Divisor k F) :
    Divisor.conorm k F (divisorNorm k K F D) = ∑ σ : Gal(F/K), σ • D := by
  classical
  refine (DFunLike.congr_fun (f := (Divisor.conorm k F).comp (divisorNorm k K F))
    (g := ∑ σ : Gal(F/K), DistribSMul.toAddMonoidHom (Divisor k F) σ)
    (divisor_hom_ext fun P => ?_) D).trans (AddMonoidHom.finsetSum_apply _ _ _)
  refine WeilDivisor.ext fun Q => ?_
  rw [AddMonoidHom.comp_apply, divisorNorm_ofPoint, AddMonoidHom.finsetSum_apply,
    Divisor.coeff_conorm, WeilDivisor.coeff_nsmul]
  have hs : WeilDivisor.coeff (∑ σ : Gal(F/K),
      DistribSMul.toAddMonoidHom (Divisor k F) σ (WeilDivisor.ofPoint P)) Q =
      ((univ.filter fun σ : Gal(F/K) => σ • P = Q).card : ℤ) := by
    rw [WeilDivisor.coeff, Finsupp.finsetSum_apply, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun σ _ => ?_
    change WeilDivisor.coeff (σ • WeilDivisor.ofPoint P) Q = _
    rw [WeilDivisor.smul_ofPoint]
    split_ifs with h
    · rw [h, WeilDivisor.coeff_ofPoint_self, Nat.cast_one]
    · rw [WeilDivisor.coeff_ofPoint_of_ne (Ne.symm h), Nat.cast_zero]
  rw [hs]
  by_cases h : P.restrict k K = Q.restrict k K
  · obtain ⟨τ, rfl⟩ := Place.exists_smul_eq_of_restrict_eq h
    rw [h, WeilDivisor.coeff_ofPoint_self, mul_one, Place.ramificationIdx_smul]
    have hc : (univ.filter fun σ : Gal(F/K) => σ • P = τ • P).card =
        Nat.card (MulAction.stabilizer Gal(F/K) P) := by
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_congr ((Equiv.mulLeft τ⁻¹).subtypeEquiv fun σ => ?_)
      rw [mem_filter_univ, MulAction.mem_stabilizer_iff, Equiv.coe_mulLeft, mul_smul,
        inv_smul_eq_iff]
    have h1 := Place.ncard_mul_card_stabilizer_eq_finrank (k := k) (F := K) P
    have h2 := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := k) (F := K) P
    have h3 : 0 < Module.finrank K F := Module.finrank_pos
    rw [hc, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1; omega)
      (h1.trans h2.symm)]
    push_cast
    rfl
  · rw [WeilDivisor.coeff_ofPoint_of_ne (Ne.symm h), mul_zero, mul_zero, filter_eq_empty_iff.mpr]
    · simp
    · rintro σ - rfl
      exact h (Place.restrict_smul σ P).symm

/-- The norm of a principal divisor is the divisor of the norm. -/
theorem divisorNorm_principal (hK : IsFunctionField k K) (hF : IsFunctionField k F) (z : Fˣ) :
    divisorNorm k K F (Divisor.principal hF z) =
      Divisor.principal hK (Units.map (Algebra.norm K) z) := by
  apply Divisor.conorm_injective k F hF
  rw [conorm_divisorNorm, Divisor.conorm_principal k F hK hF]
  have h : Units.map (algebraMap K F : K →* F) (Units.map (Algebra.norm K) z) =
      ∏ σ : Gal(F/K), Units.map (σ : F →* F) z := by
    apply Units.ext
    rw [Units.coe_prod]
    exact Algebra.norm_eq_prod_automorphisms K (z : F)
  rw [h, ← Divisor.principalHom_ofMul hF (∏ _, _), ofMul_prod, map_sum]
  exact sum_congr rfl fun σ _ => smul_principal hF σ z

end SectionConjecture.Standard.HasseNorm
