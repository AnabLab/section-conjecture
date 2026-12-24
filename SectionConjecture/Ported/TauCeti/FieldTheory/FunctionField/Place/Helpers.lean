/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Ported for the chain rule from TauCeti revision f74e4de5aba4abe3e6b27b7cc6db2fdef6c49c56.
Sources:
  TauCeti/Algebra/BigOperators/Finset/Pairs.lean
  TauCeti/FieldTheory/FunctionField/Different/Tame.lean
  TauCeti/FieldTheory/FunctionField/Place/Basic.lean
  TauCeti/FieldTheory/FunctionField/Place/Completion/Basic.lean
  TauCeti/FieldTheory/FunctionField/Place/Filtration.lean
  TauCeti/FieldTheory/FunctionField/Place/RatFunc/Basic.lean
  TauCeti/FieldTheory/FunctionField/Place/RatFunc/Order.lean
-/
module

public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Fintype.Prod
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import SectionConjecture.Ported.TauCeti.FieldTheory.FunctionField.Differential.Helpers
public import TauCeti.FieldTheory.FunctionField.Different.Tame
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import Mathlib.RingTheory.Finiteness.Quotient
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence

/-! # Place and finite-sum lemmas for the chain rule -/

public section

open Finset IsDedekindDomain Polynomial UniformSpace Topology
open scoped WithZero

namespace TauCeti

/-- A sum over bounded pairs of indices of total degree less than the bound equals the
antidiagonal sum, provided the summands agree under the natural-index coercions. -/
theorem sum_fin_product_eq_sum_antidiagonal {M : Type*} [AddCommMonoid M] {n d : ℕ}
    (hd : d < n) (f : Fin n × Fin n → M) (g : ℕ × ℕ → M)
    (hfg : ∀ l, (l.1 : ℕ) + (l.2 : ℕ) = d → f l = g (l.1, l.2)) :
    (∑ l : Fin n × Fin n with (l.1 : ℕ) + (l.2 : ℕ) = d, f l) =
      ∑ l ∈ antidiagonal d, g l := by
  classical
  refine Finset.sum_bij (fun l _ ↦ ((l.1 : ℕ), (l.2 : ℕ))) ?_ ?_ ?_ ?_
  · intro l hl
    exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hl).2
  · intro l _ m _ hlm
    exact Prod.ext (Fin.ext (Prod.mk.inj hlm).1) (Fin.ext (Prod.mk.inj hlm).2)
  · intro l hl
    have hl' := Finset.mem_antidiagonal.mp hl
    refine ⟨(⟨l.1, by omega⟩, ⟨l.2, by omega⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hl'
  · intro l hl
    exact hfg l (Finset.mem_filter.mp hl).2

namespace Place

section ResidueAndCompletion

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

/-- The canonical map from an algebra acting compatibly on the valuation ring to the residue
field is reduction after the map to the valuation ring. -/
theorem algebraMap_residueField {R : Type*} [CommSemiring R] [Algebra R P.integers]
    [Algebra R P.ResidueField] [IsScalarTower R P.integers P.ResidueField] (r : R) :
    algebraMap R P.ResidueField r =
      IsLocalRing.residue P.integers (algebraMap R P.integers r) := by
  rw [IsScalarTower.algebraMap_apply R P.integers _, IsLocalRing.ResidueField.algebraMap_eq]

/-- The positive part of the order filtration is the maximal-ideal filtration of the valuation
ring: an integral function belongs to `𝔪_P ^ n` exactly when its image in the function field lies
in `P.filtration n`, that is, when `v_P(x) ≤ exp (-n)`. -/
@[simp]
theorem mem_maximalIdeal_pow_iff_coe_mem_filtration (n : ℕ) (x : P.integers) :
    x ∈ IsLocalRing.maximalIdeal P.integers ^ n ↔ (x : F) ∈ P.filtration n := by
  have hint : P.valuation.Integers P.integers :=
    P.integers_def ▸ Valuation.valuationSubring.integers P.valuation
  obtain ⟨π, hπirr⟩ := IsDiscreteValuationRing.exists_irreducible P.integers
  let e : P.integers ≃+* P.valuation.valuationSubring :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring P.integers_def)
  have heπirr : Irreducible (e π) := hπirr.map e
  have hπuni : P.valuation.IsUniformizer (e π : F) :=
    Valuation.isUniformizer_of_maximalIdeal_eq_span P.valuation heπirr.maximalIdeal_eq
  have heπ : ((e π : P.valuation.valuationSubring) : F) = (π : F) :=
    RingEquiv.coe_subringCongr_apply _ π
  have hπ : P.valuation (algebraMap P.integers F π) = WithZero.exp (-1 : ℤ) := by
    rw [ValuationSubring.algebraMap_apply, ← heπ]
    simpa [Valuation.IsUniformizer.iff, P.generator_eq_exp_neg_one] using hπuni
  have hpow : x ∈ IsLocalRing.maximalIdeal P.integers ^ n ↔
      P.valuation (algebraMap P.integers F x) ≤
        P.valuation (algebraMap P.integers F π) ^ n :=
    Set.ext_iff.mp (hint.maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow hπirr n) x
  rw [hpow, P.mem_filtration_iff, ValuationSubring.algebraMap_apply]
  simp only [hπ, ← WithZero.exp_nsmul]
  norm_num

/-- Each step of the order filtration of the completed field is closed. -/
theorem isClosed_completionPlace_filtration (a : ℤ) :
    IsClosed (P.completionPlace.filtration a : Set P.Completion) := by
  obtain ⟨s, hs0, hs⟩ := P.exists_ne_zero_ord_eq a
  convert Valued.isClosed_closedBall P.Completion
    (Valued.v.restrict (P.completionEmbedding s)) using 1
  ext x
  simp only [SetLike.mem_coe, mem_filtration_iff, completionPlace_valuation, Set.mem_ofPred_eq,
    Valuation.restrict_le_iff, valuation_completionEmbedding, P.valuation_eq_exp_neg_ord hs0, hs]

/-- Completeness of the completed field, read through the order filtration: if the terms of a
sequence agree to increasing order, `g n ≡ g m` to order `m` whenever `m ≤ n`, then some completed
function agrees with each term `g n` to order `n`. -/
theorem exists_forall_sub_mem_completionPlace_filtration {g : ℕ → P.Completion}
    (hg : ∀ ⦃m n : ℕ⦄, m ≤ n → g n - g m ∈ P.completionPlace.filtration m) :
    ∃ x : P.Completion, ∀ n : ℕ, x - g n ∈ P.completionPlace.filtration n := by
  have hcauchy : CauchySeq g := by
    refine (Valued.hasBasis_uniformity P.Completion ℤᵐ⁰).cauchySeq_iff.mpr fun γ _ ↦ ?_
    obtain ⟨n, hn⟩ := WithZero.exists_exp_neg_natCast_lt
      (MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ)
    refine ⟨n, fun m hm l hl ↦ ?_⟩
    have hdiff : g l - g m ∈ P.completionPlace.filtration n := by
      simpa using (P.completionPlace.filtration n).sub_mem (hg hl) (hg hm)
    rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding, ← completionPlace_valuation]
    exact (P.completionPlace.mem_filtration_iff.mp hdiff).trans_lt hn
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, fun n ↦ ?_⟩
  have hclosed := (P.isClosed_completionPlace_filtration n).preimage
    (continuous_id.sub (continuous_const (y := g n)))
  exact hclosed.mem_of_tendsto hx (Filter.eventually_ge_atTop n |>.mono fun m hm ↦ hg hm)

/-- The completed valuation ring is complete for the adic topology of its maximal ideal. In
particular it is a Henselian local ring (`TauCeti.IsAdicComplete.henselianLocalRing`). -/
instance isAdicComplete_completionIntegers :
    IsAdicComplete (IsLocalRing.maximalIdeal P.completionPlace.integers)
      P.completionPlace.integers where
  toIsHausdorff := inferInstance
  prec' f hf := by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top,
      mem_maximalIdeal_pow_iff_coe_mem_filtration] at hf ⊢
    obtain ⟨x, hx⟩ := P.exists_forall_sub_mem_completionPlace_filtration
      (g := fun n ↦ (f n : P.Completion)) fun m n hmn ↦ by
        simpa using (P.completionPlace.filtration m).neg_mem (hf hmn)
    have hx0 : x ∈ P.completionPlace.integers := by
      have h := (P.completionPlace.filtration 0).add_mem (hx 0)
        (P.completionPlace.mem_filtration_zero_iff.mpr (f 0).2)
      simpa [P.completionPlace.mem_filtration_zero_iff] using h
    refine ⟨⟨x, hx0⟩, fun n ↦ ?_⟩
    simpa using (P.completionPlace.filtration n).neg_mem (hx n)

end ResidueAndCompletion

section RatFunc

variable {k : Type*} [Field k]

/-- `x⁻¹` has order one at the place at infinity: it is the uniformizer in which Laurent expansions
and residues at `P_∞` are taken. -/
theorem ord_infty_inv_X : (infty k).ord (RatFunc.X : RatFunc k)⁻¹ = 1 := by
  rw [ord_inv, ord_infty, RatFunc.intDegree_X, neg_neg]

/-- **A place of `k(x)` is the place at infinity exactly when `x` has a pole there.** -/
theorem X_notMem_integers_iff_eq_infty {P : Place k (RatFunc k)} :
    (RatFunc.X : RatFunc k) ∉ P.integers ↔ P = infty k := by
  refine ⟨fun h ↦ exists_algebraMap_notMem_integers_iff_eq_infty.mp
    ⟨Polynomial.X, by rwa [RatFunc.algebraMap_X]⟩, ?_⟩
  rintro rfl
  rw [mem_integers_iff_ord_nonneg, ord_infty, RatFunc.intDegree_X]
  omega

/-- The place of a linear polynomial `X - a` is rational. -/
theorem degree_adicOfIrreducible_X_sub_C (a : k) :
    (adicOfIrreducible (irreducible_X_sub_C a)).degree = 1 := by
  simp

/-- `X - a` has order one at its own finite place. -/
@[simp]
theorem ord_adicOfIrreducible_X_sub_C_self (a : k) :
    (adicOfIrreducible (irreducible_X_sub_C a)).ord (RatFunc.X - RatFunc.C a) = 1 := by
  classical
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
    ord_adicOfIrreducible_algebraMap_irreducible _ (irreducible_X_sub_C a),
    ite_eq_left (Associated.refl _)]

/-- `X - a` has order zero at every finite place other than its own. -/
@[simp]
theorem ord_adicOfIrreducible_X_sub_C_of_not_associated {q : k[X]} (hq : Irreducible q) {a : k}
    (h : ¬Associated q (X - C a)) :
    (adicOfIrreducible hq).ord (RatFunc.X - RatFunc.C a) = 0 := by
  classical
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
    ord_adicOfIrreducible_algebraMap_irreducible hq (irreducible_X_sub_C a), ite_eq_right h]

end RatFunc

section Tame

universe u u' v v'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k F] [Algebra F F'] [Algebra k k'] [Algebra k' F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional F F']
variable [Algebra.IsSeparable F F']

attribute [local instance 10] Place.algebraIntegersExtension
  Place.isScalarTowerIntegersExtension
variable (k F)

/-- **Tameness read on residue fields**: a place `P'` of `F' / k` is tame over `F` exactly when
the residue extension `F'_{P'} / F_P` of the two places is separable and `e(P' ∣ P)` is nonzero in
`F_P`. -/
theorem isTame_iff_isSeparable_residueField (P' : Place k F') :
    IsTame k F P' ↔ Algebra.IsSeparable (P'.restrict k F).ResidueField P'.ResidueField ∧
      ((ramificationIdx F P' : ℕ) : (P'.restrict k F).ResidueField) ≠ 0 := by
  have hS := algebraMap_mem_integers_of_mem_integralClosure k F P'
  have hconstants : ∀ c : k, algebraMap k F' c ∈
      integralClosure (P'.restrict k F).integers F' := fun c ↦
    isIntegral_integers_algebraMap (F' := F') (P'.restrict k F) c
  let _ : Algebra k (integralClosure (P'.restrict k F).integers F') :=
    ((algebraMap k F').codRestrict _ hconstants).toAlgebra
  let _ : IsScalarTower k (integralClosure (P'.restrict k F).integers F') F' :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : (centerIntegralClosure k F P').asIdeal.IsMaximal :=
    (centerIntegralClosure k F P').isPrime.isMaximal (centerIntegralClosure k F P').ne_bot
  let _ : Field ((P'.restrict k F).integers ⧸
      IsLocalRing.maximalIdeal (P'.restrict k F).integers) := Ideal.Quotient.field _
  let _ : Field (integralClosure (P'.restrict k F).integers F' ⧸
      (centerIntegralClosure k F P').asIdeal) := Ideal.Quotient.field _
  -- The residue ring of `𝒪_P` is by definition the residue field of `P`.
  let e₀ : ((P'.restrict k F).integers ⧸ IsLocalRing.maximalIdeal (P'.restrict k F).integers) ≃+*
      (P'.restrict k F).ResidueField := RingEquiv.refl _
  let e : (integralClosure (P'.restrict k F).integers F' ⧸
      (centerIntegralClosure k F P').asIdeal) ≃+* P'.ResidueField :=
    (Ideal.quotEquivOfEq (by rw [centerIntegralClosure_def])).trans
      (P'.quotientAlgEquivResidueField hS).toRingEquiv
  have he : (algebraMap (P'.restrict k F).ResidueField P'.ResidueField).comp e₀.toRingHom =
      e.toRingHom.comp (algebraMap ((P'.restrict k F).integers ⧸
        IsLocalRing.maximalIdeal (P'.restrict k F).integers) _) := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun r ↦ ?_)
    simp only [RingHom.coe_comp, Function.comp_apply, Ideal.Quotient.algebraMap_mk_of_liesOver,
      e, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.trans_apply,
      Ideal.quotEquivOfEq_mk, AlgEquiv.coe_ringEquiv, quotientAlgEquivResidueField_mk,
      residueHom_apply]
    -- `e₀` is the identity and `Ideal.Quotient.mk` of the maximal ideal is the residue map, but
    -- only after unfolding `IsLocalRing.ResidueField` to the quotient: `e₀` expects an argument
    -- of the quotient type, so rewriting with `IsLocalRing.residue_def` under it gives an
    -- ill-typed motive. `change` restates the left side at the residue-field type instead.
    change algebraMap _ _ (IsLocalRing.residue _ r) = _
    rw [IsLocalRing.ResidueField.algebraMap_residue]
    exact congrArg _ (Subtype.ext (by simp [IsScalarTower.algebraMap_apply _ F F']))
  rw [isTame_iff]
  exact and_congr (Algebra.IsSeparable.iff_of_equiv_equiv e₀ e he) Iff.rfl

end Tame

end Place

end TauCeti
