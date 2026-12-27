/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.BaseChangeTower
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.InvariantSum
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import SectionConjecture.Ported.TauCeti.NumberField.Cyclotomic.CyclicSubextension
import SectionConjecture.Ported.TauCeti.NumberField.Cyclotomic.LocalDegree
import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion

/-!
# Cyclotomic extensions that split a Brauer class locally

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/NumberTheory/ClassFieldTheory/Global/Cyclotomic/Splitting.lean`.
This excerpt keeps the local splitting criterion and its application to a
cyclic subextension of a prime-power cyclotomic field. The local base change
spells out the place below each completion. This excerpt uses earlier ports
without the module system.

## References

* J. S. Milne, *Class Field Theory*, Chapter VII, Proposition 7.2 and Lemma 7.3.
-/

noncomputable section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain _root_.NumberField
open _root_.ValuativeRel
open scoped AdicCompletionExtension

variable (K : Type) [Field K] [NumberField K]

/-- An extension `L` of a number field `K` without real places kills all localizations of a
Brauer class `x` of `K` as soon as, at every place `w` of `L` above a place `v` in the support of
`x`, the local class of `x` at `v` dies in the extension `L_w / K_v`. -/
theorem brLocalization_brBaseChange_eq_zero_of_forall (L : Type) [Field L] [NumberField L]
    [Algebra K L] [IsTotallyComplex L] (x : Br K)
    (h : ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) ∈ brauerSupport K x →
      brBaseChange ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion L)
        (brBaseChange K ((w.under (𝓞 K)).adicCompletion K) x) = 0) :
    brLocalization L (brBaseChange K L x) = 0 := by
  refine Prod.ext (DFinsupp.ext fun w => ?_) (funext fun w => ?_)
  · simp only [brLocalization_fst_apply, Prod.fst_zero, DFinsupp.zero_apply]
    rw [brBaseChange_brBaseChange K L (w.adicCompletion L),
      ← brBaseChange_brBaseChange K ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion L)]
    by_cases hv : w.under (𝓞 K) ∈ brauerSupport K x
    · exact h w hv
    · rw [(finiteInvAt_eq_zero_iff K (w.under (𝓞 K)) x).mp
        (finiteInvAt_eq_zero_of_notMem_brauerSupport K hv), map_zero]
  · simp only [brLocalization_snd_apply, Prod.snd_zero, Pi.zero_apply]
    exact brCompletion_eq_zero_of_isComplex w (IsTotallyComplex.isComplex w) _

/-- **Cyclic cyclotomic extensions split `ℓ`-primary Brauer classes locally.** Let `x` be a
Brauer class of a number field `K` killed by a power of a prime `ℓ`. For all large `r`, every
cyclotomic extension `F/K` of level `ℓ ^ r` contains an intermediate field `E`, Galois with cyclic
Galois group over `K`, after extension to which all localizations of `x` vanish. This theorem
makes no assertion that the global base-changed class itself vanishes. -/
theorem eventually_exists_isCyclic_brLocalization_eq_zero {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℕ}
    (x : Br K) (hx : ℓ ^ k • x = 0) :
    ∀ᶠ r in Filter.atTop, ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      [IsCyclotomicExtension {ℓ ^ r} K F], ∃ E : IntermediateField K F,
        IsGalois K E ∧ IsCyclic Gal(E/K) ∧ brLocalization E (brBaseChange K E x) = 0 := by
  -- For large `r`, the local degree above every place of `brauerSupport K x` of every subfield
  -- of index at most two is divisible by `ℓ ^ k`, and `ℓ ^ r > 2`.
  filter_upwards [Filter.eventually_ge_atTop 2,
    (Filter.eventually_all_finset (brauerSupport K x)).2 fun v _ =>
      IsCyclotomicExtension.eventually_pow_dvd_finrank_adicCompletion_of_finrank_le.{0} hℓ k 2 v]
    with r hr hloc F _ _ _ _
  have h2 : 2 < ℓ ^ r := lt_of_lt_of_le (by norm_num)
    ((Nat.pow_le_pow_left hℓ.two_le 2).trans (Nat.pow_le_pow_right hℓ.pos hr))
  obtain ⟨E, hgal, hcyc, hdeg, hcx⟩ :=
    TauCeti.NumberField.exists_isTotallyComplex_isCyclic_subextension_prime_pow K F hℓ h2
  exact ⟨E, hgal, hcyc, brLocalization_brBaseChange_eq_zero_of_forall K E x fun w hv =>
    brBaseChange_eq_zero_of_dvd_finrank _ _ (hloc _ hv F E hdeg w) _
      (by rw [← map_nsmul, hx, map_zero])⟩

end TauCeti.ClassFieldTheory
