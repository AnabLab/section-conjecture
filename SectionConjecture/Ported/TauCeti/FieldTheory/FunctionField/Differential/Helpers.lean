/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Ported for the chain rule from TauCeti revision f74e4de5aba4abe3e6b27b7cc6db2fdef6c49c56.
Sources:
  TauCeti/FieldTheory/FunctionField/Differential/Kaehler.lean
  TauCeti/FieldTheory/FunctionField/Differential/Cotrace.lean
  TauCeti/FieldTheory/FunctionField/Place/Basic.lean
  TauCeti/FieldTheory/FunctionField/Place/Degree.lean
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.FieldTheory.FunctionField.Differential.Cotrace
public import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
public import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.RingTheory.Valuation.Polynomial

/-! # Derivation, cotrace, and residue-field lemmas for the chain rule -/

public section

open KaehlerDifferential Polynomial
open scoped IntermediateField

namespace TauCeti

section Separating

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {x : F}
  (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]

/-- **The chain rule for a separating element**: every `k`-derivation `D` of `F` into an
`F`-module satisfies `D y = (dy/dx) • D x`. In particular a derivation is determined by its value
at `x`. -/
theorem _root_.Derivation.apply_eq_derivativeOfSeparating_smul {M : Type*} [AddCommGroup M]
    [Module F M] [Module k M] [IsScalarTower k F M] (D : Derivation k F M) (y : F) :
    D y = derivativeOfSeparating hx y • D x := by
  rw [← D.liftKaehlerDifferential_comp_D, ← derivativeOfSeparating_smul_D hx y,
    LinearMap.map_smul, D.liftKaehlerDifferential_comp_D]

/-- Differentiating with respect to a translate `x - a` of a separating element is differentiating
with respect to `x`. -/
theorem derivativeOfSeparating_sub_algebraMap {a : k}
    (hxa : Transcendental k (x - algebraMap k F a)) [Algebra.IsSeparable k⟮x - algebraMap k F a⟯ F]
    (y : F) : derivativeOfSeparating hxa y = derivativeOfSeparating hx y := by
  have h1 : derivativeOfSeparating hxa x = 1 := by
    have h := derivativeOfSeparating_self hxa
    rwa [map_sub, Derivation.map_algebraMap, sub_zero] at h
  rw [(derivativeOfSeparating hxa).apply_eq_derivativeOfSeparating_smul hx y, h1, smul_eq_mul,
    mul_one]

end Separating

section ExtendScalars

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {k' F' : Type*} [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F']
variable [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

/-- **Derivatives are stable under extension of scalars**: if `x` is separating for `F / k` and its
image is separating for `F' / k'`, then differentiating with respect to `x` commutes with
`F → F'`: `dy/dx` computed in `F'` is the image of `dy/dx` computed in `F`. -/
theorem derivativeOfSeparating_algebraMap {x : F} (hx : Transcendental k x)
    [Algebra.IsSeparable k⟮x⟯ F] (hx' : Transcendental k' (algebraMap F F' x))
    [Algebra.IsSeparable k'⟮algebraMap F F' x⟯ F'] (y : F) :
    derivativeOfSeparating hx' (algebraMap F F' y) =
      algebraMap F F' (derivativeOfSeparating hx y) := by
  -- `y ↦ dy/dx` in `F'` restricts to a `k`-derivation `F → F'`, so the chain rule for `x` applies
  -- to it.
  have h := (((derivativeOfSeparating hx').restrictScalars k).compAlgebraMap F)
    |>.apply_eq_derivativeOfSeparating_smul hx y
  simp only [Derivation.compAlgebraMap_apply, Derivation.restrictScalars_apply,
    derivativeOfSeparating_self] at h
  rw [h, Algebra.smul_def, mul_one]

end ExtendScalars

section Cotrace

universe u u' v v'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional F F']
variable [Algebra.IsSeparable F F'] [FiniteDimensional k k'] [Algebra.IsSeparable k k']

/-- **The local components of a cotrace over one fibre**: for a place `P` of `F` and `v ∈ F'`,
the local components at the places `P'` over `P` of `Cotr ω`, evaluated at `v`, sum to the local
component of `ω` at `P` evaluated at `Tr_{F'/F} v`, up to the trace of `k' / k`:

`Tr_{k'/k} (∑_{P' ∣ P} (Cotr ω)_{P'} v) = ω_P (Tr_{F'/F} v)`.

This is the defining identity of the cotrace on the fibre-constant repartition that is `v` over `P`
and `0` elsewhere. -/
theorem trace_finsum_repartitionDualComponent_weilDifferentialCotrace (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (ω : ↥(weilDifferentialSpace k F)) (P : Place k F) (v : F') :
    Algebra.trace k k' (∑ᶠ (P' : Place k' F') (_ : P'.restrict k F = P),
        repartitionDualComponent (weilDifferentialCotrace k' F' hF hF' ω :
          Module.Dual k' ↥(repartitionSpace k' F')) P' v) =
      repartitionDualComponent (ω : Module.Dual k ↥(repartitionSpace k F)) P
        (Algebra.trace F F' v) := by
  classical
  let β : ↥(relativeRepartitionSpace k F F') :=
    ⟨Pi.single P v, mem_relativeRepartitionSpace_iff.mpr <| Filter.eventually_cofinite.mpr <|
      (Set.finite_singleton P).subset fun Q hQ ↦ by
        by_contra hne
        exact hQ (by simp [Pi.single_eq_of_ne (Set.mem_singleton_iff.not.mp hne)])⟩
  have htr : repartitionTrace k F F' hF β = singleRepartition P (Algebra.trace F F' v) :=
    Subtype.ext <| funext fun Q ↦ by
      rw [repartitionTrace_apply]
      rcases eq_or_ne Q P with rfl | hQ
      · simp [β]
      · simp [β, hQ, singleRepartition_of_ne hQ]
  rw [repartitionDualComponent_apply, ← htr, ← trace_weilDifferentialCotrace_apply hF hF' ω β,
    apply_eq_finsum_repartitionDualComponent (weilDifferentialCotrace k' F' hF hF' ω).2]
  congr 1
  refine finsum_congr fun P' ↦ ?_
  rw [relativeRepartitionPullback_apply]
  by_cases hP' : P'.restrict k F = P <;> simp [β, hP']

end Cotrace

namespace Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {P : Place k F}

/-- The valuation ring of a place is the valuation subring of its underlying valuation. -/
theorem integers_def (P : Place k F) : P.integers = P.valuation.valuationSubring := by
  apply SetLike.ext
  intro f
  rw [P.mem_integers_iff, Valuation.mem_valuationSubring_iff]

/-- **A polynomial in a function congruent to a constant `c` is a unit at `P` when it does not
vanish at `c`**: if `v_P (z - c) < 1` and `R (c) ≠ 0`, then `v_P (R (z)) = 1`. -/
theorem valuation_aeval_eq_one_of_valuation_sub_lt_one {z : F} {c : k}
    (hz : P.valuation (z - algebraMap k F c) < 1) {R : k[X]} (hR : R.eval c ≠ 0) :
    P.valuation (aeval z R) = 1 := by
  -- Shift the variable: `R (z)` is `R (X + c)` evaluated at `z - c`, with constant term `R (c)`.
  have hv : P.valuation.IsEquiv P.integers.valuation := by
    rw [integers_def]; exact Valuation.isEquiv_valuation_valuationSubring _
  have h := valuation_aeval_eq_one P.algebraMap_mem_integers
    ((Valuation.isEquiv_iff_val_lt_one.mp hv).mp hz) (p := R.comp (X + C c))
    (by simpa [coeff_zero_eq_eval_zero] using hR)
  rw [aeval_comp, map_add, aeval_X, aeval_C, sub_add_cancel] at h
  exact (Valuation.isEquiv_iff_val_eq_one.mp hv).mpr h

variable (P) in
/-- The residue field of a rational place is `k` itself, hence separable over `k`. -/
theorem isSeparable_residueField_of_degree_eq_one (hP : P.degree = 1) :
    Algebra.IsSeparable k P.ResidueField :=
  Algebra.IsSeparable.of_algHom k k (AlgEquiv.ofBijective (Algebra.ofId k P.ResidueField)
    ⟨(algebraMap k P.ResidueField).injective,
      P.degree_eq_one_iff_algebraMap_surjective.mp hP⟩).symm.toAlgHom

variable (P) in
/-- Over a perfect field of constants the residue field of every place of an algebraic function
field is separable over the constants, being a finite extension of a perfect field. -/
theorem isSeparable_residueField_of_perfectField [PerfectField k] (hF : IsFunctionField k F) :
    Algebra.IsSeparable k P.ResidueField :=
  have := P.finiteDimensional_residueField hF
  inferInstance

/-- **A polynomial vanishing at a separable value is separable**: if the residue field of `P` is
separable over `k`, `z` is regular at `P`, and `q(z)` vanishes at `P` for an irreducible
`q ∈ k[X]`, then `q` is separable. Up to a unit, `q` is the minimal polynomial over `k` of the
value of `z` at `P`. -/
theorem separable_of_ord_aeval_pos [Algebra.IsSeparable k P.ResidueField]
    {z : F} (hz : 0 ≤ P.ord z) {q : k[X]} (hq : Irreducible q) (hqz : 0 < P.ord (aeval z q)) :
    q.Separable := by
  set z' : P.integers := ⟨z, P.mem_integers_iff_ord_nonneg.mpr hz⟩
  have hcoe : (aeval z' q : F) = aeval z q := (aeval_algebraMap_apply F z' q).symm
  have hne : (aeval z' q : F) ≠ 0 := fun h ↦ by
    rw [← hcoe, h, ord_zero] at hqz
    exact hqz.false
  -- The value of `z` at `P` is a root of `q`.
  have hroot : aeval (algebraMap P.integers P.ResidueField z') q = 0 := by
    rw [aeval_algebraMap_apply, IsLocalRing.ResidueField.algebraMap_eq,
      P.residue_eq_zero_iff_ord_pos hne, hcoe]
    exact hqz
  have hsep := Algebra.IsSeparable.isSeparable k (algebraMap P.integers P.ResidueField z')
  rw [IsSeparable, ← minpoly.eq_of_irreducible hq hroot] at hsep
  exact hsep.of_mul_left

end Place

end TauCeti
