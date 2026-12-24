/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Ported for the chain rule from TauCeti revision f74e4de5aba4abe3e6b27b7cc6db2fdef6c49c56.
Source: TauCeti/FieldTheory/FunctionField/Differential/Independence.lean
-/
module

public import SectionConjecture.Ported.TauCeti.FieldTheory.FunctionField.Differential.Residue
public import SectionConjecture.Ported.TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Derivative
import SectionConjecture.Ported.TauCeti.FieldTheory.FunctionField.ConstantExtension.ResidueField
import SectionConjecture.Ported.TauCeti.FieldTheory.FunctionField.Differential.ConstantExtension
import SectionConjecture.Ported.TauCeti.FieldTheory.FunctionField.Differential.LocalNonvanishing
import SectionConjecture.Ported.TauCeti.FieldTheory.FunctionField.Different.Separating
import SectionConjecture.Ported.TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Existence
import SectionConjecture.Ported.TauCeti.FieldTheory.FunctionField.Place.Extension.PrimeElement

/-!
# The chain rule for Weil differentials

We compare the local components of the two Weil differentials at a common rational place.
A finite separable extension of the constants supplies such a place. Injectivity of cotrace
then gives the identity over the original exact constant field
(Stichtenoth, *Algebraic Function Fields and Codes*, Theorem 4.3.2(a)).
-/

public section

open scoped IntermediateField

open KaehlerDifferential

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **The chain rule for Weil differentials, at a common rational place** (Stichtenoth,
Theorem 4.3.2(a)): over an exact constant field, if `x - a` and `y - b` are prime elements at the
same rational place, then the Weil differentials of the separating elements `x` and `y` satisfy
`dy = (dy/dx) · dx`. -/
theorem weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul_of_ord_eq_one
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {x y : F}
    (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (hy : Transcendental k y) [Algebra.IsSeparable k⟮y⟯ F] {P : Place k F} (hP : P.degree = 1)
    {a b : k} (hxa : P.ord (x - algebraMap k F a) = 1) (hyb : P.ord (y - algebraMap k F b) = 1) :
    letI := weilDifferentialSpaceModule hF
    weilDifferentialOfSeparating hF hy =
      derivativeOfSeparating hx y • weilDifferentialOfSeparating hF hx := by
  let := weilDifferentialSpaceModule hF
  -- The translate `x - a` is separating, with the same derivative as `x`.
  have hxa' : Transcendental k (x - algebraMap k F a) := fun h ↦ hx <| by
    simpa using (h.isIntegral.add (isIntegral_algebraMap (x := a))).isAlgebraic
  have : Algebra.IsSeparable k⟮x - algebraMap k F a⟯ F := by
    rw [sub_eq_add_neg, ← map_neg, IntermediateField.adjoin_simple_add_algebraMap]
    infer_instance
  -- One local component determines a Weil differential; compare them at `P`.
  refine Subtype.ext ((repartitionDualComponent_inj hF hex (Submodule.coe_mem _)
    (Submodule.coe_mem _) P).mp (LinearMap.ext fun u ↦ ?_))
  rw [coe_weilDifferentialSpaceModule_smul, repartitionDualComponent_repartitionDualMul,
    repartitionDualComponent_weilDifferentialOfSeparating hF hy hP hyb,
    repartitionDualComponent_weilDifferentialOfSeparating hF hx hP hxa,
    P.residue_eq_residue_mul_derivativeOfSeparating hP hxa hxa' hyb,
    derivativeOfSeparating_sub_algebraMap hx hxa', map_sub, Derivation.map_algebraMap, sub_zero,
    mul_comm]

section ConstantExtension

variable {k' F' : Type*} [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F']
  [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

/-- The descent step of the chain rule: if a finite separable constant field extension `F' = F · k'`
has a rational place `P'` lying over a place at which `q(x)` and `r(y)` are prime elements, with
`q` and `r` separable, then `dy = (dy/dx) · dx` in `F`. -/
private theorem weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul_of_constantCompositum
    [FiniteDimensional k k'] [Algebra.IsSeparable k k'] [FiniteDimensional F F']
    (h : constantCompositum F k' F' = ⊤) (hF : IsFunctionField k F) {x y : F}
    (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (hy : Transcendental k y) [Algebra.IsSeparable k⟮y⟯ F] {P' : Place k' F'}
    (hdeg : P'.degree = 1) (hx0 : 0 ≤ (P'.restrict k F).ord x) (hy0 : 0 ≤ (P'.restrict k F).ord y)
    {q r : Polynomial k} (hq : q.Separable) (hr : r.Separable)
    (hqx : (P'.restrict k F).ord (Polynomial.aeval x q) = 1)
    (hry : (P'.restrict k F).ord (Polynomial.aeval y r) = 1) :
    letI := weilDifferentialSpaceModule hF
    weilDifferentialOfSeparating hF hy =
      derivativeOfSeparating hx y • weilDifferentialOfSeparating hF hx := by
  let := weilDifferentialSpaceModule hF
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top h
  -- The rational place `P'` makes `k'` the exact constant field of `F'`.
  have hex' : IsIntegrallyClosedIn k' F' := P'.isIntegrallyClosedIn_of_degree_eq_one hdeg
  have hx' : Transcendental k' (algebraMap F F' x) :=
    ((transcendental_algebraMap_iff (algebraMap F F').injective).mpr hx).extendScalars k'
  have hy' : Transcendental k' (algebraMap F F' y) :=
    ((transcendental_algebraMap_iff (algebraMap F F').injective).mpr hy).extendScalars k'
  have := isSeparable_adjoin_algebraMap_of_constantCompositum_eq_top (k := k) (x := x) h
  have := isSeparable_adjoin_algebraMap_of_constantCompositum_eq_top (k := k) (x := y) h
  have := isSeparable_of_constantCompositum_eq_top (k := k) h
  let := weilDifferentialSpaceModule hF'
  have he := Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) h P'
  obtain ⟨a, ha⟩ := Place.exists_ord_sub_algebraMap_eq_one_of_ord_aeval_eq_one hdeg he hx0 hq hqx
  obtain ⟨b, hb⟩ := Place.exists_ord_sub_algebraMap_eq_one_of_ord_aeval_eq_one hdeg he hy0 hr hry
  have hup := weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul_of_ord_eq_one hF' hex' hx'
    hy' hdeg ha hb
  refine weilDifferentialCotrace_injective (k' := k') (F' := F') hF hF' ?_
  rw [weilDifferentialCotrace_smul,
    weilDifferentialCotrace_weilDifferentialOfSeparating h hF hy,
    weilDifferentialCotrace_weilDifferentialOfSeparating h hF hx,
    ← derivativeOfSeparating_algebraMap hx hx', hup]

end ConstantExtension

/-- **The chain rule for Weil differentials** (Stichtenoth, Theorem 4.3.2(a)): over any exact
constant field, the Weil differentials of any two separating elements `x` and `y` satisfy
`dy = (dy/dx) · dx`. Stichtenoth assumes `k` perfect; here `k` is arbitrary, and `F` need not have
any rational place. -/
theorem weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {x y : F}
    (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (hy : Transcendental k y) [Algebra.IsSeparable k⟮y⟯ F] :
    letI := weilDifferentialSpaceModule hF
    weilDifferentialOfSeparating hF hy =
      derivativeOfSeparating hx y • weilDifferentialOfSeparating hF hx := by
  -- Choose a place `P` with residue field separable over `k`, at which `x` and `y` are units and
  -- some `q(x)` and `r(y)` are prime elements.
  obtain ⟨P, hPsep, hP⟩ := ((Place.infinite_setOf_isSeparable_residueField hF hx).sdiff
    (((Place.finite_setOf_forall_irreducible_ord_aeval_ne_one hF hx).union
      (Place.finite_setOf_forall_irreducible_ord_aeval_ne_one hF hy)).union
        ((Place.finite_setOf_ord_ne_zero hF x).union
          (Place.finite_setOf_ord_ne_zero hF y)))).nonempty
  simp only [Set.mem_ofPred_eq, Set.mem_union, not_or, not_and, not_forall, not_not] at hPsep hP
  obtain ⟨⟨hxq, hyq⟩, hx0, hy0⟩ := hP
  obtain ⟨q, hq, hqx⟩ := hxq hx0.ge
  obtain ⟨r, hr, hry⟩ := hyq hy0.ge
  -- The values of `x` and `y` at `P` are separable over `k`, so `q` and `r` are separable.
  have hqs := P.separable_of_ord_aeval_pos hx0.ge hq (by rw [hqx]; exact one_pos)
  have hrs := P.separable_of_ord_aeval_pos hy0.ge hr (by rw [hry]; exact one_pos)
  -- Enlarge the constants until the places over `P` are rational, and pick one of them.
  have := P.finiteDimensional_residueField hF
  obtain ⟨F', k', _, _, h, hdeg⟩ :=
    Place.exists_constantCompositum_eq_top_and_forall_degree_eq_one hF hex P
  have := finiteDimensional_of_constantCompositum_eq_top (k := k) h
  obtain ⟨P', rfl⟩ := Place.restrict_surjective (hF.of_constantCompositum_eq_top h) P
  exact weilDifferentialOfSeparating_eq_derivativeOfSeparating_smul_of_constantCompositum h hF hx hy
    (hdeg P' rfl) hx0.ge hy0.ge hqs hrs hqx hry

end TauCeti
