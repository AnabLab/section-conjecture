/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Norm
public import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.Formation

/-!
# Computing norms with coset representatives

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, files
`TauCeti/FieldTheory/Galois/AbsoluteGaloisGroup/FiniteExtension.lean` and
`TauCeti/FieldTheory/Galois/AbsoluteGaloisGroup/Norm.lean`.
Includes the product formulas and the finite dimension instance for open subgroups.
The fixed-field lemma comes from the earlier port.
The action of the fixing-subgroup equivalence reduces by definition on the pin.
-/

public noncomputable section

namespace TauCeti

open IntermediateField

variable {K : Type*} [Field K]

/-- **The fixed field of an open subgroup of `G_K` is a finite extension of `K`**: the subgroup
fixing it is the open subgroup itself. -/
instance finiteDimensional_fixedField_toSubgroup (U : OpenSubgroup (AbsoluteGaloisGroup K)) :
    FiniteDimensional K (fixedField U.toSubgroup) := by
  rw [← InfiniteGalois.isOpen_iff_finite, ← toSubgroup_eq_fixingSubgroup_of_fixedField_eq rfl]
  exact U.isOpen

/-- **Products over `G_K ⧸ U` are products over `Gal(E/K)`**: if the fixed field of the open
subgroup `U` is a normal intermediate field `E` of `Kˢ/K`, then restricting coset representatives
to `E` is a bijection `G_K ⧸ U → Gal(E/K)`. So a product over the cosets of `U` of a function of
the restricted representatives is the product of that function over `Gal(E/K)`. -/
theorem prod_restrictNormal_out {M : Type*} [CommMonoid M]
    {U : OpenSubgroup (AbsoluteGaloisGroup K)} {E : IntermediateField K (SeparableClosure K)}
    [Normal K E] (hU : fixedField U.toSubgroup = E)
    [Fintype (AbsoluteGaloisGroup K ⧸ U.toSubgroup)] [Fintype Gal(E/K)] (f : Gal(E/K) → M) :
    ∏ q : AbsoluteGaloisGroup K ⧸ U.toSubgroup,
        f ((q.out : AbsoluteGaloisGroup K).restrictNormal E) = ∏ σ, f σ := by
  let e : AbsoluteGaloisGroup K ⧸ U.toSubgroup ≃ Gal(E/K) :=
    (Subgroup.quotientEquivOfEq (toSubgroup_eq_fixingSubgroup_of_fixedField_eq hU)).trans
      (quotientFixingSubgroupEquiv K (SeparableClosure K) E).toEquiv
  refine Fintype.prod_equiv e _ _ fun q ↦ congrArg f ?_
  -- `e` sends the class of `q.out`, which is `q`, to the restriction of `q.out`.
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  rw [Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk]
  exact (quotientFixingSubgroupEquiv_mk _).symm

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

variable {E E' : IntermediateField K (SeparableClosure K)} [Algebra E E']
  [IsScalarTower E E' (SeparableClosure K)] [FiniteDimensional E E']
  {W W' : OpenSubgroup (AbsoluteGaloisGroup K)}

/-- **The relative norm of `E'/E` is the product of the conjugates over `G_E`**: if `W` and `W'`
are open subgroups of `G_K` with fixed fields `E ⊆ E'`, then the norm `N_{E'/E} x`, read in `Kˢ`,
is the product of the translates of `x` by representatives of the cosets of `W'` in `W`. The
extension `E'/E` need not be normal. -/
theorem coe_norm_eq_prod_quotient_out (hW : fixedField W.toSubgroup = E)
    (hW' : fixedField W'.toSubgroup = E') (x : E') :
    ((Algebra.norm E x : E) : SeparableClosure K) =
      ∏ q : W.toSubgroup ⧸ W'.toSubgroup.subgroupOf W.toSubgroup,
        (q.out : AbsoluteGaloisGroup K) (x : SeparableClosure K) := by
  let φ := IsScalarTower.toAlgHom E E' (SeparableClosure K)
  have : IsGalois E (SeparableClosure K) := IsGalois.tower_top_of_isGalois K E _
  have := Algebra.IsSeparable.of_algHom E (SeparableClosure K) φ
  have hsplits : ∀ y : E', ((minpoly E y).map (algebraMap E (SeparableClosure K))).Splits :=
    fun y => IsSepClosed.splits_codomain _ (Algebra.IsSeparable.isSeparable E y)
  -- `W` is `Gal(Kˢ/E)`, and under this identification `W'` is the subgroup fixing `φ(E') = E'`.
  let e : W.toSubgroup ≃* (SeparableClosure K ≃ₐ[E] SeparableClosure K) :=
    (MulEquiv.subgroupCongr (toSubgroup_eq_fixingSubgroup_of_fixedField_eq hW)).trans
      E.fixingSubgroupEquiv
  have he (g : W.toSubgroup) (y : SeparableClosure K) : e g y = (g : AbsoluteGaloisGroup K) y := by
    rfl
  have hmem (g : W.toSubgroup) :
      g ∈ W'.toSubgroup.subgroupOf W.toSubgroup ↔ e g ∈ φ.fieldRange.fixingSubgroup := by
    rw [Subgroup.mem_subgroupOf, toSubgroup_eq_fixingSubgroup_of_fixedField_eq hW',
      IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun h ↦ ?_, fun h y hy ↦ h y ⟨⟨y, hy⟩, rfl⟩⟩
    rintro _ ⟨y, rfl⟩
    exact h _ y.2
  -- The cosets of `W'` in `W` are the `E`-embeddings of `E'` in `Kˢ`, and those in an algebraic
  -- closure of `Kˢ`.
  let f : W.toSubgroup ⧸ W'.toSubgroup.subgroupOf W.toSubgroup ≃
      (E' →ₐ[E] AlgebraicClosure (SeparableClosure K)) := (Quotient.congr e.toEquiv fun a b ↦ by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, hmem, map_mul, map_inv]
      -- `e.toEquiv` is `e` as a function.
      rfl).trans
    ((FieldTheory.fixingSubgroupQuotientEquivAlgHom φ).trans
      (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits (AlgebraicClosure (SeparableClosure K))
        (SeparableClosure K) hsplits))
  refine (algebraMap (SeparableClosure K) (AlgebraicClosure (SeparableClosure K))).injective ?_
  rw [map_prod, ← IntermediateField.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply E (SeparableClosure K),
    Algebra.norm_eq_prod_embeddings (K := E) (L := E') (E := AlgebraicClosure (SeparableClosure K))]
  refine (Fintype.prod_equiv f _ _ fun q ↦ ?_).symm
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  -- `f` sends the coset of `g` to the embedding `e g ∘ φ`, read in the algebraic closure; the
  -- first step, the coset of `g` to the coset of `e g`, is `Quotient.congr` on a representative,
  -- and `e g` acts on `Kˢ` as `g` by `he`.
  rw [Equiv.trans_apply, Equiv.trans_apply,
    Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits_apply_apply]
  exact congrArg (algebraMap _ _) ((congrArg (· x)
    (FieldTheory.fixingSubgroupQuotientEquivAlgHom_mk φ (e q.out))).trans (he q.out x)).symm

end TauCeti
