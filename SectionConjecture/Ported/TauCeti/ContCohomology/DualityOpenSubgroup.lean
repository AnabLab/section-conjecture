/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.OpenSubgroup

/-!
# Tate's duality maps ascend from an open subgroup to a coinduced module

Ported from `TauCeti/RepresentationTheory/Homological/ContCohomology/Cup/Duality/OpenSubgroup.lean`
at TauCeti revision `42c232351753f8efa24db70069ad189c0c6b22a0`: the results of that file which its
pinned version lacks.

Let `U` be an open subgroup of finite index of a profinite group `G`, `A` a finite discrete
`U`-module and `N` a discrete `G`-module. The `(2,0)` evaluation pairing of the coinduced module
`Coind_U^G A` is the corestriction of the `(2,0)` evaluation pairing of `U`
(`TauCeti.ContCohomology.explicitDualityPairing20_explicitCoeff2_toInternalHom`). Together with
the `(1,1)` and `(0,2)` shapes of the pinned file, this shows that if corestriction is bijective on
`H²(-, N)` and Tate's duality map `αᵢ` is bijective for the `U`-module `A`, then `αᵢ` is bijective
for the `G`-module `Coind_U^G A`.

## Main results

* `TauCeti.ContCohomology.dualityMap0_bijective_discreteCoind_of_bijective`,
  `TauCeti.ContCohomology.dualityMap1_bijective_discreteCoind_of_bijective`,
  `TauCeti.ContCohomology.dualityMap2_bijective_discreteCoind_of_bijective`: perfectness of the
  duality maps ascends from an open subgroup to a coinduced module.
-/

namespace TauCeti.ContCohomology

universe uG uM uN uA

/-- Bijectivity of a curried biadditive pairing is preserved by bijective changes of variables
and target. Copied from the upstream `TauCeti/Algebra/Group/Hom/Instances.lean`
(`AddMonoidHom.bijective_of_bijective_pairing`). -/
private theorem bijective_of_bijective_pairing
    {X X' Y Y' Z Z' : Type*}
    [AddZero X] [AddZero X'] [AddZeroClass Y] [AddMonoid Y']
    [AddCommMonoid Z] [AddCommMonoid Z']
    (P : X →+ Y →+ Z) (P' : X' →+ Y' →+ Z')
    (eX : X' →+ X) (eY : Y' →+ Y) (eZ : Z →+ Z')
    (hX : Function.Bijective eX) (hY : Function.Bijective eY)
    (hZ : Function.Bijective eZ) (hP : Function.Bijective P)
    (hcomm : ∀ x y, P' x y = eZ (P (eX x) (eY y))) :
    Function.Bijective P' := by
  have h : (P' : X' → Y' →+ Z') =
      (AddMonoidHom.compHom eZ : (Y' →+ Z) → Y' →+ Z') ∘
        (AddMonoidHom.compHom' eY) ∘ P ∘ eX := by
    funext x
    ext y
    simpa using hcomm x y
  rw [h]
  exact (AddMonoidHom.compHom_bijective hZ).comp
    ((AddMonoidHom.compHom'_bijective hY).comp (hP.comp hX))

section TracePairing

variable (G : Type uG) [Group G] [TopologicalSpace G] [ContinuousMul G] (U : Subgroup G)
  [U.FiniteIndex] (A : Type uA) [AddCommGroup A] [DistribMulAction U A]
  (N : Type uN) [AddCommGroup N] [DistribMulAction G N]

/-- The pairing `(F, f) ↦ tr (g ↦ F g (f g))` of the coinduced modules `Coind_U^G Hom(A, N)` and
`Coind_U^G A`, with values in `N`: the evaluation pairing of `G` read through
`TauCeti.DiscreteCoind.toInternalHom`. It is the trace of the pointwise evaluation pairing
(`tracePairing_apply`), which is what lets the naturality of the cup product in the pairing compare
the two sides of the Shapiro identities below. Copied from the pinned file, where it is private. -/
private noncomputable def tracePairing :
    DiscreteCoind G U (InternalHom U A N) →+ DiscreteCoind G U A →+ N :=
  (InternalHom.evalPairing G).comp (DiscreteCoind.toInternalHom U A N).toAddMonoidHom

private theorem tracePairing_eq_evalPairing_toInternalHom
    (F : DiscreteCoind G U (InternalHom U A N)) (f : DiscreteCoind G U A) :
    tracePairing G U A N F f =
      InternalHom.evalPairing G (DiscreteCoind.toInternalHom U A N F) f :=
  rfl

private theorem tracePairing_apply (F : DiscreteCoind G U (InternalHom U A N))
    (f : DiscreteCoind G U A) :
    tracePairing G U A N F f = DiscreteCoind.trace G U N
      (DiscreteCoind.pointwisePairing U (InternalHom.evalPairing U)
        (InternalHom.evalPairing_equivariant (G := U)) F f) := by
  rw [tracePairing_eq_evalPairing_toInternalHom, InternalHom.evalPairing_apply,
    DiscreteCoind.toAddMonoidHom_toInternalHom_apply]

private theorem tracePairing_smul (g : G) (F : DiscreteCoind G U (InternalHom U A N))
    (f : DiscreteCoind G U A) :
    tracePairing G U A N (g • F) (g • f) = g • tracePairing G U A N F f := by
  rw [tracePairing_eq_evalPairing_toInternalHom,
    _root_.map_smul (DiscreteCoind.toInternalHom U A N) g F, InternalHom.evalPairing_equivariant,
    tracePairing_eq_evalPairing_toInternalHom]

end TracePairing

section Shapiro

variable (G : Type uG) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (U : Subgroup G) [U.FiniteIndex] (hU : IsOpen (U : Set G))
  (A : Type uA) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction U A] [ContinuousSMul U A] [Finite A]
  (N : Type uN) [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]

/-- **The `(2,0)` evaluation pairing of a coinduced module is the corestriction of the `(2,0)`
evaluation pairing of the subgroup**: a degree-two class with values in the coinduced internal
hom, read in `Hom(Coind_U^G A, N)` through `TauCeti.DiscreteCoind.toInternalHom`, pairs with an
invariant coinduced element to the corestriction of the pairing of their Shapiro images. -/
theorem explicitDualityPairing20_explicitCoeff2_toInternalHom
    (F : H2 G (DiscreteCoind G U (InternalHom U A N))) (x : H0 G (DiscreteCoind G U A)) :
    explicitDualityPairing20 G (DiscreteCoind G U A) N
        (explicitCoeff2 G (DiscreteCoind G U (InternalHom U A N))
          (DiscreteCoind.toInternalHom U A N) continuous_of_discreteTopology F) x =
      explicitCor2 G N U hU
        (explicitDualityPairing20 U A N
          (explicitShapiro2 G U (InternalHom U A N) (U.isClosed_of_isOpen hU) F)
          (explicitShapiro0 G U A x)) := by
  rw [explicitDualityPairing20_def, explicitDualityPairing20_def, explicitCor2_explicitCup20,
    AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  have h₁ := explicitCoeff2_explicitCup20 G (DiscreteCoind G U (InternalHom U A N))
    (DiscreteCoind G U A) N (InternalHom G (DiscreteCoind G U A) N)
    (DiscreteCoind G U A) N (tracePairing G U A N) continuous_of_discreteTopology
    (tracePairing_smul G U A N) (InternalHom.evalPairing G) continuous_of_discreteTopology
    (InternalHom.evalPairing_equivariant (G := G)) (DiscreteCoind.toInternalHom U A N)
    (DistribMulActionHom.id G) (DistribMulActionHom.id G) continuous_of_discreteTopology
    continuous_id (fun F' f ↦ by
      simp only [DistribMulActionHom.id_apply, tracePairing_eq_evalPairing_toInternalHom]) F x
  have h₂ := explicitCoeff2_explicitCup20 G (DiscreteCoind G U (InternalHom U A N))
    (DiscreteCoind G U A) (DiscreteCoind G U N)
    (DiscreteCoind G U (InternalHom U A N)) (DiscreteCoind G U A) N
    (DiscreteCoind.pointwisePairing U (InternalHom.evalPairing U)
      (InternalHom.evalPairing_equivariant (G := U))) continuous_of_discreteTopology
    (fun g f f' ↦ DiscreteCoind.pointwisePairing_smul U (InternalHom.evalPairing U)
      (InternalHom.evalPairing_equivariant (G := U)) g f f') (tracePairing G U A N)
    continuous_of_discreteTopology (tracePairing_smul G U A N)
    (DistribMulActionHom.id G) (DistribMulActionHom.id G) (DiscreteCoind.trace G U N)
    continuous_id DiscreteCoind.continuous_trace (fun F' f ↦ by
      simp only [DistribMulActionHom.id_apply, tracePairing_apply]) F x
  simp only [explicitCoeff2_id, explicitCoeff0_id, AddMonoidHom.id_apply] at h₁ h₂
  exact h₁.symm.trans h₂.symm

section Ascent

variable [ContinuousSMul U (InternalHom U A N)]
include hU

/-- **Perfectness of `α₀` ascends from an open subgroup to a coinduced module.** If
corestriction on `H²(-, N)` is bijective and `α₀` is bijective for the `U`-module `A`, then
`α₀` is bijective for `Coind_U^G A`. -/
theorem dualityMap0_bijective_discreteCoind_of_bijective
    (hcor : Function.Bijective (explicitCor2 G N U hU))
    (h : Function.Bijective (dualityMap0 U A N)) :
    Function.Bijective (dualityMap0 G (DiscreteCoind G U A) N) := by
  let c := explicitCoeff2 G (DiscreteCoind G U (InternalHom U A N))
    (DiscreteCoind.toInternalHom U A N) continuous_of_discreteTopology
  let ec := AddEquiv.ofBijective c
    (explicitCoeff2_bijective G _ (DiscreteCoind.toInternalHom_bijective U A N hU))
  let eY : H2 G (InternalHom G (DiscreteCoind G U A) N) →+
      H2 U (InternalHom U A N) :=
    (explicitShapiro2 G U (InternalHom U A N) (U.isClosed_of_isOpen hU)).toAddMonoidHom.comp
      ec.symm.toAddMonoidHom
  refine bijective_of_bijective_pairing (dualityMap0 U A N)
    (dualityMap0 G (DiscreteCoind G U A) N) (explicitShapiro0 G U A).toAddMonoidHom eY
    (explicitCor2 G N U hU) (explicitShapiro0 G U A).bijective ?_ hcor h fun x y ↦ ?_
  · exact (explicitShapiro2 G U (InternalHom U A N)
      (U.isClosed_of_isOpen hU)).bijective.comp ec.symm.bijective
  · rw [dualityMap0_eq_explicitDualityPairing20,
      dualityMap0_eq_explicitDualityPairing20]
    have hc : c (ec.symm y) = y := ec.apply_symm_apply y
    have hec : ec.symm (c (ec.symm y)) = ec.symm y := congrArg ec.symm hc
    rw [← hc, explicitDualityPairing20_explicitCoeff2_toInternalHom G U hU]
    simp only [eY, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hec]

omit [ContinuousSMul U (InternalHom U A N)] in
/-- **Perfectness of `α₁` ascends from an open subgroup to a coinduced module.** -/
theorem dualityMap1_bijective_discreteCoind_of_bijective
    (hcor : Function.Bijective (explicitCor2 G N U hU))
    (h : Function.Bijective (dualityMap1 U A N)) :
    Function.Bijective (dualityMap1 G (DiscreteCoind G U A) N) := by
  let c := explicitCoeff1 G (DiscreteCoind G U (InternalHom U A N))
    (DiscreteCoind.toInternalHom U A N) continuous_of_discreteTopology
  let ec := AddEquiv.ofBijective c
    (explicitCoeff1_bijective G _ (DiscreteCoind.toInternalHom_bijective U A N hU))
  let eY : H1 G (InternalHom G (DiscreteCoind G U A) N) →+
      H1 U (InternalHom U A N) :=
    (explicitShapiro1 G U (InternalHom U A N)
      (U.isClosed_of_isOpen hU)).toAddMonoidHom.comp ec.symm.toAddMonoidHom
  refine bijective_of_bijective_pairing (dualityMap1 U A N)
    (dualityMap1 G (DiscreteCoind G U A) N)
    (explicitShapiro1 G U A (U.isClosed_of_isOpen hU)).toAddMonoidHom eY
    (explicitCor2 G N U hU) (explicitShapiro1 G U A
      (U.isClosed_of_isOpen hU)).bijective ?_ hcor h fun x y ↦ ?_
  · exact (explicitShapiro1 G U (InternalHom U A N)
      (U.isClosed_of_isOpen hU)).bijective.comp ec.symm.bijective
  · rw [dualityMap1_eq_neg_explicitDualityPairing11,
      dualityMap1_eq_neg_explicitDualityPairing11]
    have hc : c (ec.symm y) = y := ec.apply_symm_apply y
    have hec : ec.symm (c (ec.symm y)) = ec.symm y := congrArg ec.symm hc
    rw [← hc, explicitDualityPairing11_explicitCoeff1_toInternalHom G U hU, map_neg]
    simp only [eY, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hec]

omit [Finite A] in
/-- **Perfectness of `α₂` ascends from an open subgroup to a coinduced module.** -/
theorem dualityMap2_bijective_discreteCoind_of_bijective
    (hcor : Function.Bijective (explicitCor2 G N U hU))
    (h : Function.Bijective (dualityMap2 U A N)) :
    Function.Bijective (dualityMap2 G (DiscreteCoind G U A) N) := by
  let c := explicitCoeff0 G (DiscreteCoind G U (InternalHom U A N))
    (DiscreteCoind.toInternalHom U A N)
  let ec := AddEquiv.ofBijective c
    (explicitCoeff0_bijective G _ (DiscreteCoind.toInternalHom_bijective U A N hU))
  let eY : H0 G (InternalHom G (DiscreteCoind G U A) N) →+
      H0 U (InternalHom U A N) :=
    (explicitShapiro0 G U (InternalHom U A N)).toAddMonoidHom.comp ec.symm.toAddMonoidHom
  refine bijective_of_bijective_pairing (dualityMap2 U A N)
    (dualityMap2 G (DiscreteCoind G U A) N)
    (explicitShapiro2 G U A (U.isClosed_of_isOpen hU)).toAddMonoidHom eY
    (explicitCor2 G N U hU) (explicitShapiro2 G U A
      (U.isClosed_of_isOpen hU)).bijective ?_ hcor h fun x y ↦ ?_
  · exact (explicitShapiro0 G U (InternalHom U A N)).bijective.comp ec.symm.bijective
  · rw [dualityMap2_eq_explicitDualityPairing02,
      dualityMap2_eq_explicitDualityPairing02]
    have hc : c (ec.symm y) = y := ec.apply_symm_apply y
    have hec : ec.symm (c (ec.symm y)) = ec.symm y := congrArg ec.symm hc
    rw [← hc, explicitDualityPairing02_explicitCoeff0_toInternalHom G U hU]
    simp only [eY, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hec]

end Ascent

end Shapiro

end TauCeti.ContCohomology
