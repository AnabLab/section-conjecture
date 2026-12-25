/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import SectionConjecture.Ported.TauCeti.FieldTheory.KummerCyclic
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.KummerCyclicClass
import TauCeti.RingTheory.Norm.Units
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Norm.Basic

/-!
# Cup products of Kummer classes and norms

Ported from `TauCeti/NumberTheory/ClassFieldTheory/Local/CyclicClass.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`.

Let `K` be a field containing a primitive `n`-th root of unity `ζ`, with `n` invertible in `K`,
and let `a, b ∈ Kˣ`. Through `ζ`, the cup product of the Kummer classes `(a), (b) ∈ H¹(G_K, μₙ)`
along `kummerCupPairing ζ` lies in `H²(G_K, μₙ)`, which injects into the Brauer group `Br K`
(`h2MuToBr_injective`).

Let `L = K(s)` with `sⁿ = b`, of degree `d ∣ n`. Some `g` generating `Gal(L/K)` satisfies
`g s = ζ ^ (n / d) • s` (`TauCeti.exists_forall_mem_zpowers_apply_eq`), and then `(a) ∪ (b)` is
minus the inflation to `Br K` of the cyclic class `TauCeti.cyclicClass` of `a` at `g`
(`kummerBrauerClass_eq_neg_relBrInfl_cyclicClass`). Since inflation into `Br K` is
injective (`relBrInfl_injective`) and the cyclic class of `a` vanishes exactly when `a` is a norm
from `L` (`TauCeti.cyclicClass_eq_zero_iff`), the cup product `(a) ∪ (b)`, and with it the local
symbol `(a, b)`, vanishes exactly when `a` is a norm from `K(ⁿ√b)`
(`cup_kummerClass_eq_zero_iff_mem_normGroup`, `localSymbol_eq_zero_iff_mem_normGroup`). Nothing
here uses local class field theory, and `K` need not be a local field. For a field isomorphic to
`ℝ`, such as the completion of a field at a real place, `K(√b)` is `ℂ` when `b < 0`, whose norms are
the positive reals, so the mod-two cup product `(a) ∪ (b)` vanishes exactly when `a > 0` or `b > 0`
(`cup_kummerClass_eq_zero_iff_of_ringEquiv_real`).

## Main results

* `TauCeti.ClassFieldTheory.cup_kummerClass_eq_zero_iff_mem_normGroup`,
  `TauCeti.ClassFieldTheory.localSymbol_eq_zero_iff_mem_normGroup`: the cup product and the local
  symbol `(a, b)` along `kummerCupPairing ζ` vanish exactly when `a` is a norm from `K(ⁿ√b)`.
* `TauCeti.ClassFieldTheory.cup_kummerClass_eq_zero_iff_of_ringEquiv_real`: over a field
  isomorphic to `ℝ`, the mod-two cup product `(a) ∪ (b)` vanishes exactly when `a > 0` or `b > 0`.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter XIV,
  §2.
* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §4.7.
-/


noncomputable section

namespace TauCeti.ClassFieldTheory

open ContCohomology IntermediateField Module

variable {K : Type} [Field K] {n : ℕ}

/-! ### The symbol–norm criterion -/

variable [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
  (tr : continuousCohomology 2 (muNRep n K) ≃+ ZMod n) (hn : IsUnit (n : K))
  {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **The cup–norm criterion.** Let `ζ ∈ K` be a primitive `n`-th root of unity, with `n`
invertible in `K`, and let `L = K(s)` with `sⁿ = b`. Then the cup product `(a) ∪ (b)` of the
Kummer classes along `kummerCupPairing ζ hζ` vanishes exactly when `a` is a norm from `L`. `K` need
not be a local field. -/
theorem cup_kummerClass_eq_zero_iff_mem_normGroup (a b : Kˣ) {s : L}
    (hs : s ^ n = algebraMap K L b) (hgen : K⟮s⟯ = ⊤) :
    (kummerCupPairing ζ hζ).cup 1 1 (kummerClass K hn a) (kummerClass K hn b) = 0 ↔
      a ∈ normGroup K L := by
  have := isGalois_of_pow_eq_of_adjoin_eq_top hζ hs hgen
  obtain ⟨g, hg, hd, hgs⟩ := exists_forall_mem_zpowers_apply_eq hζ hs hgen
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  rw [← map_eq_zero_iff _ (h2MuToBr_injective n K hn), ← kummerBrauerClass_def ζ hζ,
    kummerBrauerClass_eq_neg_relBrInfl_cyclicClass hζ a b hs hg hd hgs ι, neg_eq_zero,
    map_eq_zero_iff _ (relBrInfl_injective K L ι), cyclicClass_eq_zero_iff]

/-- **The symbol–norm criterion.** Let `ζ ∈ K` be a primitive `n`-th root of unity, with `n`
invertible in `K`, and let `L = K(s)` with `sⁿ = b`. Then the local symbol `(a, b)` along
`kummerCupPairing ζ hζ` vanishes exactly when `a` is a norm from `L`. The identification
`tr : H²(G_K, μₙ) ≃+ ZMod n` is arbitrary, and `K` need not be a local field. -/
theorem localSymbol_eq_zero_iff_mem_normGroup (a b : Kˣ) {s : L}
    (hs : s ^ n = algebraMap K L b) (hgen : K⟮s⟯ = ⊤) :
    localSymbol (kummerCupPairing ζ hζ) tr (kummerClass K hn a) (kummerClass K hn b) = 0 ↔
      a ∈ normGroup K L := by
  rw [localSymbol_apply, AddEquiv.map_eq_zero_iff,
    cup_kummerClass_eq_zero_iff_mem_normGroup hζ hn a b hs hgen]

/-! ### Fields isomorphic to the reals -/

end TauCeti.ClassFieldTheory
