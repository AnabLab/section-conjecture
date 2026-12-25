/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.InvariantMap
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Torsion

/-!
# The local invariant on roots-of-unity cohomology

Ported from `TauCeti/NumberTheory/ClassFieldTheory/Brauer/RootsOfUnity.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`.

For a nonarchimedean local field `F` and an exponent `n` invertible in `F`, the Kummer
coefficient map identifies `H²(F, μₙ)` with the `n`-torsion of the Brauer group. The local
invariant `invMap F`, normalized by arithmetic Frobenius, therefore identifies it with the
`n`-torsion of `ℚ/ℤ`. The class of invariant `1/n` determines the normalized equivalence
`h2MuEquivZMod F hn : H²(F, μₙ) ≃+ ZMod n`.

The normalization is characterized by `toRatAddCircle_h2MuEquivZMod`: a class whose image in the
Brauer group has invariant `k/n` maps to `k`. In particular, the inverse image of `1` has
Brauer invariant `1/n`. This is the degree-two identification used after taking the cup product
of two Kummer classes in the cohomological local symbol.

Only invertibility in the field is required, not in its valuation ring. Thus in characteristic
zero the construction works for every nonzero `n`, including exponents divisible by the residue
characteristic (`h2MuEquivZMod_mixed`).

An isomorphism of coefficient objects `e : μₙ ≅ T` transports the invariant to
`h2EquivZModOfMuNRepIso F hn e : H²(F, T) ≃+ ZMod n`. When `F` contains a primitive `n`th root of
unity `ζ`, the root identifies the trivial coefficients `ℤ/n` with `μₙ`, and
`h2FpEquivZMod hζ : H²(F, ℤ/n) ≃+ ZMod n` is the transported invariant. In particular
`H²(F, ℤ/n)` then has exactly `n` elements.

## Main definitions

* `h2MuEquivZMod`: the normalized identification `H²(F, μₙ) ≃+ ZMod n`.
* `explicitH2MuEquivZMod`: the normalized identification `H²(G_F, μₙ) ≃+ ZMod n` on explicit
  degree-two cohomology classes
  (`TauCeti.ContCohomology.H2 (AbsoluteGaloisGroup F) (KummerCoeff F n)`).
* `h2EquivZModOfMuNRepIso`: its transport `H²(F, T) ≃+ ZMod n` along a coefficient isomorphism
  `μₙ ≅ T`.
* `h2FpEquivZMod`: the normalized identification `H²(F, ℤ/n) ≃+ ZMod n` with trivial
  coefficients, given a primitive `n`th root of unity in `F`.

## Main results

* `range_invMap_comp_h2MuToBr`: the Kummer classes have precisely the `n`-torsion invariants.
* `toRatAddCircle_h2MuEquivZMod`, `toRatAddCircle_explicitH2MuEquivZMod`: the forward
  identifications respect the Brauer invariant.
* `invMap_h2MuToBr_h2MuEquivZMod_symm`: the inverse has the prescribed Brauer invariant.
* `h2MuEquivZMod_eq_iff`: the invariant characterizes each residue.
* `h2MuEquivZMod_mixed`: the identification exists for every nonzero exponent in
  characteristic zero.
* `toRatAddCircle_h2FpEquivZMod`, `h2FpEquivZMod_eq_iff`: the normalization with trivial
  coefficients.
* `natCard_cohomFp_two_absoluteGaloisGroup_of_isPrimitiveRoot`: `H²(F, ℤ/n)` has `n` elements.
* `finrank_cohomFp_two_absoluteGaloisGroup_of_isPrimitiveRoot`: `H²(F, ℤ/n)` has rank one over
  `ℤ/n` when `1 < n`.

## References

* J.-P. Serre, *Local Fields*, Chapter XIII, §3 and Chapter XIV, §2.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (6.2.1).
-/

noncomputable section

namespace TauCeti.ClassFieldTheory

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- The local invariants of roots-of-unity cohomology are exactly the `n`-torsion of `ℚ/ℤ`,
when `n` is invertible in the field. -/
theorem range_invMap_comp_h2MuToBr (hn : IsUnit (n : F)) :
    ((invMap F).toAddMonoidHom.comp (h2MuToBr n F)).range =
      AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (n : ℤ) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [AddSubgroup.torsionBy.nsmul_iff, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      ← map_nsmul, (h2MuToBr_range n F hn _).mp ⟨y, rfl⟩, map_zero]
  · intro hx
    have hz : n • (invMap F).symm x = 0 := by
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp hx, map_zero]
    obtain ⟨y, hy⟩ := (h2MuToBr_range n F hn _).mpr hz
    exact ⟨y, by simp [hy]⟩

/-- The normalized local invariant `H²(F, μₙ) ≃+ ℤ/n`, for `n` invertible in the field.
It sends a class of Brauer invariant `k/n` to `k`. -/
def h2MuEquivZMod (hn : IsUnit (n : F)) :
    continuousCohomology 2 (muNRep n F) ≃+ ZMod n :=
  letI : NeZero (n : F) := ⟨hn.ne_zero⟩
  let f := (invMap F).toAddMonoidHom.comp (h2MuToBr n F)
  let hf : Function.Injective f := (invMap F).injective.comp (h2MuToBr_injective n F hn)
  let hr : Set.range f = (AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (n : ℤ) : Set _) := by
    rw [← AddMonoidHom.coe_range, range_invMap_comp_h2MuToBr F hn]
  let hu := (AddCircle.existsUnique_apply_eq_coe_period_div (1 : ℚ) hf hr).exists
  (AddCircle.zmodAddEquivOfInjectiveOfRangeEqTorsionBy (1 : ℚ)
    (NeZero.pos_of_neZero_natCast F) hf hr hu.choose_spec).symm

/-- **The normalized local invariant on explicit `H²(G_F, μₙ)`** (`KummerCoeff F n`), for `n`
invertible in `F`, obtained by composing `h2MuEquivZMod` with `galRepOfModuleH2Equiv`. -/
def explicitH2MuEquivZMod (hn : IsUnit (n : F)) :
    ContCohomology.H2 (AbsoluteGaloisGroup F) (KummerCoeff F n) ≃+ ZMod n :=
  (galRepOfModuleH2Equiv (ZMod n) F (KummerCoeff F n)).trans (h2MuEquivZMod F hn)

/-! ### Coefficients identified with roots of unity -/

open CategoryTheory in
/-- **The local invariant on `H²` with coefficients identified with `μₙ`**: an isomorphism of
coefficient objects `e : μₙ ≅ T` transports `h2MuEquivZMod` to `H²(F, T)`. The identification of
coefficients is essential: an arbitrary coefficient object, such as the zero module, need not have
`H²` isomorphic to `ℤ/n`. -/
def h2EquivZModOfMuNRepIso (hn : IsUnit (n : F)) {T : GalRep n F} (e : muNRep n F ≅ T) :
    continuousCohomology 2 T ≃+ ZMod n :=
  ((continuousCohomologyFunctor (ZMod n) _ 2).mapIso
    e).toContinuousLinearEquiv.toLinearEquiv.toAddEquiv.symm.trans (h2MuEquivZMod F hn)

-- The left-hand side is stated through `dsimp% only`: Mathlib's `continuousCohomologyFunctor` is
-- an `abbrev`, which `simp` unfolds to a `homologyMap` before it looks a term up.
open CategoryTheory in
open CategoryTheory in
/-! ### Trivial coefficients -/

section TrivialFp

variable {F} [NeZero n]

/-- **The local invariant on `H²(F, ℤ/n)` with trivial coefficients**, for `F` containing a
primitive `n`th root of unity `ζ`. The root identifies the trivial coefficients `ℤ/n` with `μₙ`
(`muNRepIsoTrivialFp`), and `h2FpEquivZMod` is the specialization of `h2EquivZModOfMuNRepIso`
to that identification. -/
def h2FpEquivZMod {ζ : F} (hζ : IsPrimitiveRoot ζ n) :
    cohomFp n (Field.absoluteGaloisGroup F) 2 ≃+ ZMod n :=
  h2EquivZModOfMuNRepIso F hζ.neZero'.out.isUnit (muNRepIsoTrivialFp n F hζ)

end TrivialFp

end TauCeti.ClassFieldTheory
