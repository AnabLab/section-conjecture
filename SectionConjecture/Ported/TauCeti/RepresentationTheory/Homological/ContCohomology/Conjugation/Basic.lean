/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation

/-!
# Conjugation on explicit first continuous cohomology: additions

Ported from `TauCeti/RepresentationTheory/Homological/ContCohomology/Conjugation/Basic.lean` at
TauCeti revision `42c232351753f8efa24db70069ad189c0c6b22a0`: the three results of that file that
the pinned `TauCeti/RepresentationTheory/Homological/ContCohomology/Conjugation.lean` lacks.

`explicitMap1_eq_of_conj` identifies the maps on `H¹` of compatible pairs differing by conjugation
and the corresponding coefficient action. A continuous `N`-equivariant coefficient map `f` with
`f (g • m) = k • g • f m` intertwines the two conjugation actions of `g` up to the same factor `k`
(`explicitCoeff1_smul_of_map_smul`).
-/

namespace TauCeti.ContCohomology

open _root_.Subgroup

universe uG uH uM uN uK uA

section Conjugation

variable (G : Type uG) [Group G] [TopologicalSpace G]
  (M : Type uM) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  (H : Type uH) [Monoid H] [TopologicalSpace H]
  (N : Type uN) [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction H N] [ContinuousSMul H N]

/-- Conjugating the group map of a compatible pair and composing its coefficient map with the
same group element's action leaves the map on explicit `H¹` unchanged. This is the
compatible-pair form of the conjugation invariance in Neukirch, Schmidt and Wingberg,
*Cohomology of Number Fields*, Chapter I, §5. -/
theorem explicitMap1_eq_of_conj
    (φ ψ : H →ₜ* G) (f q : M →+ N) (hf : Continuous f)
    (hφ : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (g : G) (hconj : ∀ h, ψ h = g⁻¹ * φ h * g)
    (hqf : ∀ m, q m = f (g • m)) :
    explicitMap1 G M H N ψ q
      ((hf.comp (continuous_const.smul continuous_id)).congr fun m => (hqf m).symm)
      (fun h m => by
        calc
          q (ψ h • m) = f (g • (ψ h • m)) := hqf _
          _ = f (φ h • (g • m)) := by
            rw [hconj, mul_smul, mul_smul, smul_inv_smul]
          _ = h • f (g • m) := hφ _ _
          _ = h • q m := congrArg (h • ·) (hqf m).symm) =
      explicitMap1 G M H N φ f hf hφ := by
  apply AddMonoidHom.ext
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitMap1_mk, explicitMap1_mk, H1pi_eq_iff]
    refine mem_B1_iff.2 ⟨f ((c : G → M) g), fun h => ?_⟩
    simp only [Pi.sub_apply, cocyclesMap1_apply, hqf, hconj]
    rw [groupCohomology.smul_apply_inv_mul_mul_of_isCocycle₁ (mem_Z1_iff.1 c.property).2,
      map_add, map_sub, hφ]
    abel

end Conjugation

section

variable {G : Type uG} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- The degree-two inverse-conjugation homotopy preserves continuity. -/
theorem continuous_inverseConjugationHomotopy2 {K : Type uK} [Group K]
    [TopologicalSpace K] [SeparatelyContinuousMul K] {A : Type uA} [Sub A]
    [TopologicalSpace A] [ContinuousSub A] (g : K) {c : K × K → A}
    (hc : Continuous c) : Continuous (inverseConjugationHomotopy2 g c) :=
  (hc.comp (continuous_const.prodMk
    ((continuous_mul_const g).comp (continuous_const_mul g⁻¹)))).sub
    (hc.comp (continuous_id.prodMk continuous_const))

/-- **Coefficient maps intertwine conjugation up to a twist.** If a continuous `N`-equivariant
coefficient map `f : M → M'` satisfies `f (g • m) = k • g • f m`, then the map it induces on
`H¹(N, -)` satisfies the same relation with the conjugation action of `g`. For `k = 1` this says
that a `G`-equivariant coefficient map induces a `G`-equivariant map on `H¹(N, -)`. -/
theorem explicitCoeff1_smul_of_map_smul {M' : Type uA} [AddCommGroup M'] [TopologicalSpace M']
    [IsTopologicalAddGroup M'] [DistribMulAction G M'] [ContinuousSMul G M']
    (N : Subgroup G) [N.Normal] (f : M →+[N] M') (hf : Continuous f) (g : G) (k : ℕ)
    (hg : ∀ m : M, f (g • m) = k • g • f m) (x : H1 N M) :
    explicitCoeff1 N M f hf (g • x) = k • g • explicitCoeff1 N M f hf x := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [smul_mk, explicitCoeff1_mk, explicitCoeff1_mk, smul_mk, ← QuotientAddGroup.mk_nsmul]
    congr 1
    ext h
    -- The coefficient leg of `explicitCoeff1_mk` is stated through `f.toMulActionHom`, so the
    -- pointwise formulas are applied as terms rather than by rewriting under that proof.
    rw [AddSubgroup.coe_nsmul, Pi.smul_apply]
    refine (cocyclesMap1_apply _ _ _ _ _ _ _ _ _ h).trans ?_
    refine Eq.trans ?_ (congrArg (k • ·) (cocyclesMap1_apply _ _ _ _ _ _ _ _ _ h)).symm
    refine Eq.trans ?_ (congrArg (fun m => k • DistribSMul.toAddMonoidHom M' g m)
      (cocyclesMap1_apply _ _ _ _ _ _ _ _ _ _)).symm
    rw [cocyclesMap1_apply]
    exact hg _

end

end TauCeti.ContCohomology
