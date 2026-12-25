/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.FieldTheory.GaloisCohomology.BrauerTorsion
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import SectionConjecture.Ported.TauCeti.ContCohomology.CorestrictionNaturality

/-!
# The Kummer sequence on subgroups of the absolute Galois group

Ported from `TauCeti/FieldTheory/GaloisCohomology/BrauerTorsion.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`: the results of that file on subgroups of `G_K`, which
the pinned version of that file lacks.

For `n` invertible in `K` and a subgroup `U` of `G_K`, the Kummer coefficient inclusion
`H²(U, μₙ) → H²(U, (Kˢ)ˣ)` has image the `n`-torsion, and it is injective when `U` is closed, by
Hilbert 90. Hence corestriction on `H²(-, μₙ)` from an open subgroup is bijective as soon as it is
bijective on `H²(-, (Kˢ)ˣ)` (`TauCeti.explicitCor2_kummerCoeff_bijective_of_unitsCoeff_bijective`).
-/

noncomputable section

universe u

namespace TauCeti

open ContCohomology

section Subgroup

variable (K : Type u) [Field K] {n : ℕ} (hn : IsUnit (n : K))
  (U : Subgroup (AbsoluteGaloisGroup K))

private theorem coe_addMonoidHom_inclDistribMulActionHom {G : Type*} [Monoid G]
    {A B C : Type*} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] (S : DiscreteShortExact G A B C) :
    (S.inclDistribMulActionHom : A →+ B) = S.incl := (rfl)

/-- The Kummer coefficient inclusion is injective on `H²` of every closed subgroup of `G_K`. -/
theorem explicitCoeff2_kummerShortExact_restrict_incl_injective
    (hU : IsClosed (U : Set (AbsoluteGaloisGroup K))) :
    Function.Injective (explicitCoeff2 U (KummerCoeff K n)
      ((kummerShortExact K n hn).restrict U).inclDistribMulActionHom
      continuous_of_discreteTopology) := by
  -- Hilbert 90 for this subgroup kills the preceding connecting map.
  have := subsingleton_H1_unitsCoeff_of_isClosed K U hU
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hx' : x ∈ ((kummerShortExact K n hn).restrict U).explicitDelta1.range := by
    rw [((kummerShortExact K n hn).restrict U).explicitLongExact_H2A]
    exact hx
  obtain ⟨y, rfl⟩ := hx'
  rw [Subsingleton.elim y 0, map_zero]

/-- The image of the Kummer coefficient inclusion on `H²` of any subgroup of `G_K` is precisely
its `n`-torsion. Unlike injectivity, this image statement does not require closedness. -/
theorem mem_range_explicitCoeff2_kummerShortExact_restrict_incl_iff
    (x : H2 U (UnitsCoeff K)) :
    x ∈ (explicitCoeff2 U (KummerCoeff K n)
      ((kummerShortExact K n hn).restrict U).inclDistribMulActionHom
      continuous_of_discreteTopology).range ↔ n • x = 0 := by
  rw [((kummerShortExact K n hn).restrict U).explicitLongExact_H2B,
    AddMonoidHom.mem_ker,
    explicitCoeff2_eq_nsmul U (UnitsCoeff K) _ continuous_of_discreteTopology
      (fun m => by
        rw [DiscreteShortExact.projDistribMulActionHom_apply, DiscreteShortExact.restrict_proj,
          kummerShortExact_proj, unitsCoeffPow_eq_nsmul])]

include hn in
/-- If corestriction on `H²` with units coefficients is bijective, so is corestriction
with roots-of-unity coefficients, for every exponent invertible in the field. -/
theorem explicitCor2_kummerCoeff_bijective_of_unitsCoeff_bijective [U.FiniteIndex]
    (hU : IsOpen (U : Set (AbsoluteGaloisGroup K)))
    (hc : Function.Bijective (explicitCor2 (AbsoluteGaloisGroup K) (UnitsCoeff K) U hU)) :
    Function.Bijective (explicitCor2 (AbsoluteGaloisGroup K) (KummerCoeff K n) U hU) := by
  let S := kummerShortExact K n hn
  let i := explicitCoeff2 (AbsoluteGaloisGroup K) (KummerCoeff K n)
    S.inclDistribMulActionHom continuous_of_discreteTopology
  let j := explicitCoeff2 U (KummerCoeff K n)
    (S.restrict U).inclDistribMulActionHom continuous_of_discreteTopology
  let c := explicitCor2 (AbsoluteGaloisGroup K) (UnitsCoeff K) U hU
  let d := explicitCor2 (AbsoluteGaloisGroup K) (KummerCoeff K n) U hU
  have hi : Function.Injective i := explicitCoeff2_kummerShortExact_incl_injective K hn
  have hj : Function.Injective j :=
    explicitCoeff2_kummerShortExact_restrict_incl_injective K hn U (U.isClosed_of_isOpen hU)
  have hcomm (x : H2 U (KummerCoeff K n)) : c (j x) = i (d x) := by
    simp only [c, j, i, d, explicitCoeff2_eq_explicitMap2,
      coe_addMonoidHom_inclDistribMulActionHom, DiscreteShortExact.restrict_incl]
    exact explicitCor2_explicitMap2_id (AbsoluteGaloisGroup K) (KummerCoeff K n) U hU
      S.incl continuous_of_discreteTopology S.incl_equivariant x
  refine ⟨fun x y h => hj (hc.1 (by rw [hcomm, hcomm, h])), fun y => ?_⟩
  obtain ⟨z, hz⟩ := hc.2 (i y)
  have hny : n • i y = 0 :=
    (mem_range_explicitCoeff2_kummerShortExact_incl_iff K hn (i y)).1 ⟨y, rfl⟩
  have hnz : n • z = 0 := hc.1 (by rw [map_nsmul, hz, hny, map_zero])
  obtain ⟨x, hx⟩ :=
    (mem_range_explicitCoeff2_kummerShortExact_restrict_incl_iff K hn U z).2 hnz
  exact ⟨x, hi (by rw [← hcomm, hx, hz])⟩

end Subgroup

end TauCeti
