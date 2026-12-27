/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.LocalArtin.Compatibility
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Local.UnitNorm
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.Subgroup
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex

/-!
# The trivial modulus and everywhere-unramified abelian extensions

Ported from the TauCetiProject/TauCeti repository at
`946f51ba1a8d53a65af9af53956768254531a388`, file
`TauCeti/NumberTheory/ClassFieldTheory/Global/AdmissibleModulus/Ramification.lean`.
Includes the definition of admissibility from
`TauCeti/NumberTheory/ClassFieldTheory/Global/AdmissibleModulus/Basic.lean` at the same revision
and the infinite-place ray subgroup lemma from
`TauCeti/NumberTheory/NumberField/Global/Ideles/Ray/Subgroup.lean` at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`.
Only the norm criterion and the unramified case are included. At a finite
place outside the support, apply the local unit norm criterion directly.
Uses earlier ports without the module system.
-/

noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- **An idele class concentrated at an infinite place outside the modulus is a ray class.** If
the infinite place `w` is not one of the real places of `𝔪`, the class of the idele that is `u` at
`w` and `1` at every other place lies in `raySubgroup 𝔪`, for every `u ∈ K_wˣ`. -/
theorem ofCompletion_mem_raySubgroup {𝔪 : Modulus K} {w : InfinitePlace K}
    (hw : ∀ w' ∈ 𝔪.infinitePart, (w' : InfinitePlace K) ≠ w) (u : w.Completionˣ) :
    IdeleClassGroup.ofCompletion (𝓞 K) K w u ∈ raySubgroup 𝔪 := by
  refine mem_raySubgroup_iff.mpr ⟨IdeleGroup.ofCompletion (𝓞 K) K w u, ?_, rfl⟩
  refine mem_ideleCongruenceSubgroup_iff.mpr ⟨fun v _ ↦ by simp, fun v _ ↦ by simp, fun w' hw' ↦ ?_⟩
  rw [InfinitePlace.ideleInfiniteCoord_ofCompletion_of_ne _ (hw w' hw'), Units.val_one, map_one]
  exact one_pos

end TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- A modulus `𝔪` of `K` is **admissible** for the extension `L/K` when the ray subgroup of `𝔪`
lies in the idele-class norm group `N_{L/K}(C_L)`: every idele class satisfying the congruence
and sign conditions of `𝔪` is a norm from `L`. -/
def IsAdmissibleModulus (𝔪 : Modulus K) : Prop :=
  raySubgroup 𝔪 ≤
    (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range

variable {K L}

/-- The defining condition of an admissible modulus. -/
theorem isAdmissibleModulus_iff {𝔪 : Modulus K} :
    IsAdmissibleModulus K L 𝔪 ↔ raySubgroup 𝔪 ≤
      (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range :=
  Iff.rfl

open scoped AdicCompletionExtension

section Ramification

variable [IsAbelianGalois K L] {𝔪 : Modulus K}

section LocalConductor

variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

/-- **Idele classes concentrated at one place that are norms.** For an abelian extension `L/K`, a
finite place `v` of `K` and a place `w` of `L` above it, the class of the idele concentrated at
`v` with component `u` is a norm from `L` exactly when `u` is a norm from `L_w`. -/
theorem ofAdicCompletion_mem_range_ideleClassNormMap_iff (u : (v.adicCompletion K)ˣ) :
    (IdeleGroup.ofAdicCompletion (𝓞 K) K v u : IdeleClassGroup (𝓞 K) K) ∈
        (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range ↔
      u ∈ normGroup (v.adicCompletion K) (w.adicCompletion L) := by
  rw [← globalArtinMap_eq_zero_iff K L IsSepClosed.lift, globalArtinMap_local, ofMul_eq_zero,
    localArtinAt_eq_one_iff_mem_normGroup v w]

end LocalConductor

namespace IsAdmissibleModulus

/-- **Primes outside an admissible modulus are unramified.** For an abelian extension `L/K` and a
modulus `𝔪` admissible for `L/K`, every prime of `L` above a finite place `v` of `K` outside the
support of `𝔪` is unramified over `K`. -/
theorem isUnramifiedAt_of_notMem_support (h : IsAdmissibleModulus K L 𝔪)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ 𝔪.support) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  have hval : 𝔪.exponent v = 0 :=
    not_not.1 (mt (Modulus.mem_support_iff_exponent_ne_zero 𝔪 v).2 hv)
  have hU : unitFiltration (v.adicCompletion K) 0 ≤
      normGroup (v.adicCompletion K) (w.adicCompletion L) := by
    intro x hx
    apply (ofAdicCompletion_mem_range_ideleClassNormMap_iff v w x).mp
    apply isAdmissibleModulus_iff.mp h
    exact mem_raySubgroup_iff.mpr ⟨_, ofAdicCompletion_mem_ideleCongruenceSubgroup_iff.mpr
      (by rwa [hval]), rfl⟩
  have : IsMulCommutative Gal(w.adicCompletion L/v.adicCompletion K) :=
    (HeightOneSpectrum.decompositionEquiv v w).surjective.isMulCommutative inferInstance
  have hc := isUnramified_of_unitFiltration_zero_le_normGroup _ _ hU
  rw [isUnramified_iff_ramificationIndex_eq_one,
    HeightOneSpectrum.ramificationIndex_adicCompletion] at hc
  exact Ideal.ramificationIdx_eq_one_iff.1 hc

/-- **Infinite places outside an admissible modulus are unramified.** For an abelian extension
`L/K` and a modulus `𝔪` admissible for `L/K`, every infinite place of `L` above an infinite place
`v` of `K` that is not one of the real places of `𝔪` is unramified over `K`: if `v` is real, the
places of `L` above it are real. -/
theorem isUnramified_of_forall_ne (h : IsAdmissibleModulus K L 𝔪) {v : InfinitePlace K}
    (hv : ∀ v' ∈ 𝔪.infinitePart, (v' : InfinitePlace K) ≠ v) (w : InfinitePlace L)
    [w.LiesOver v] :
    w.IsUnramified K := by
  by_contra hw
  have hw' : w.IsRamified K := hw
  have hvR : v.IsReal := hw'.liesOver_isReal_under w v
  -- The idele class that is `-1` at `v` satisfies the conditions of `𝔪`, so its global Artin
  -- symbol, which is the local Artin symbol of `-1` at `v`, vanishes.
  have hArt := (globalArtinMap_eq_zero_iff K L IsSepClosed.lift _).2
    (isAdmissibleModulus_iff.1 h (ofCompletion_mem_raySubgroup hv (-1)))
  rw [IdeleClassGroup.ofCompletion_apply, globalArtinMap_infiniteLocal, ofMul_eq_zero,
    infiniteLocalArtinAt_eq_one_iff_mem_normGroup v w,
    InfinitePlace.Completion.mem_normGroup_iff_of_isRamified hw' hvR] at hArt
  norm_num at hArt

end IsAdmissibleModulus

/-! ### Unramified extensions -/

omit [IsAbelianGalois K L] in
/-- **Every modulus carrying the ramified real places is admissible for an extension unramified at finite places.** Let `L/K`
be a finite Galois extension of number fields that is unramified at every finite prime, and let
`𝔪` be a modulus such that every infinite place of `L` above an infinite place of `K` outside the
real places of `𝔪` is unramified. Then `𝔪` is admissible for `L/K`. -/
theorem isAdmissibleModulus_of_isUnramifiedAt [IsGalois K L]
    (hfin : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (hinf : ∀ v : InfinitePlace K, (∀ v' ∈ 𝔪.infinitePart, (v' : InfinitePlace K) ≠ v) →
      ∀ (w : InfinitePlace L) [w.LiesOver v], w.IsUnramified K) :
    IsAdmissibleModulus K L 𝔪 := by
  refine isAdmissibleModulus_iff.2 fun c hc ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_raySubgroup_iff.1 hc
  -- Every finite component of `x` is a unit, and `L` is unramified at every finite place, so the
  -- local Artin symbols of `x` at the finite places vanish.
  have hfin' (v : HeightOneSpectrum (𝓞 K)) : localArtinAt K L v (v.ideleFiniteCoord x) = 1 := by
    obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
    have := hfin w
    refine localArtinAt_eq_one_of_normalizedValuation_eq_one _ w <|
      (normalizedValuation_eq_one_iff _).2 <| (mem_unitFiltration_zero _).1 ?_
    exact unitFiltration_antitone (Nat.zero_le _)
      (ideleCongruenceSubgroup.ideleFiniteCoord_mem_unitFiltration hx _)
  -- At a real place of `𝔪` the component of `x` is positive; at any other infinite place the
  -- places of `L` above are unramified. Either way the local Artin symbol vanishes.
  have hinf' (v : InfinitePlace K) : infiniteLocalArtinAt K L v (v.ideleInfiniteCoord x) = 1 := by
    by_cases hv : ∃ v' ∈ 𝔪.infinitePart, (v' : InfinitePlace K) = v
    · obtain ⟨v', hv', rfl⟩ := hv
      exact infiniteLocalArtinAt_eq_one_of_pos v'.property
        ((mem_ideleCongruenceSubgroup_iff.1 hx).2.2 v' hv')
    · push Not at hv
      obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
      exact infiniteLocalArtinAt_eq_one_of_isUnramified _ w (hinf _ hv w) _
  -- By the local–global character formula, the global Artin symbol of the class of `x` vanishes.
  rw [QuotientGroup.mk'_apply, ← globalArtinMap_eq_zero_iff K L IsSepClosed.lift]
  exact globalArtinMap_eq_zero_of_forall_eq_one K L _ hfin' hinf'

/-- **The trivial modulus is admissible exactly for unramified extensions.** For an abelian
extension `L/K` of number fields, the trivial modulus is admissible for `L/K` exactly when `L/K`
is unramified at every finite prime and at every infinite place. -/
theorem isAdmissibleModulus_one_iff :
    IsAdmissibleModulus K L (Modulus.one K) ↔
      (∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) ∧
        IsUnramifiedAtInfinitePlaces K L := by
  refine ⟨fun h ↦ ⟨fun w ↦ h.isUnramifiedAt_of_notMem_support (v := w.under (𝓞 K)) (by simp) w,
    ⟨fun w ↦ h.isUnramified_of_forall_ne (v := w.comap (algebraMap K L)) (by simp) w⟩⟩,
    fun ⟨hfin, hinf⟩ ↦ ?_⟩
  exact isAdmissibleModulus_of_isUnramifiedAt hfin fun _ _ w _ ↦ hinf.isUnramified w

end Ramification

end TauCeti.ClassFieldTheory
