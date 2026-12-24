import TauCeti.Algebra.Category.ModuleCat.Topology.Homology
import TauCeti.RepresentationTheory.Homological.ContCohomology.CochainComparison

/-!
# Vanishing of `H³` in inhomogeneous cochains

Mathlib's `continuousCohomology` is the homology of the homogeneous cochain complex, and TauCeti
compares it with continuous inhomogeneous cochains only up to degree two
(`TauCeti/RepresentationTheory/Homological/ContCohomology/CochainComparison.lean`). This file
adds the one statement in degree three that the Hochschild–Serre sequence needs: if
`continuousCohomology 3` of a discrete module vanishes, every continuous inhomogeneous
`3`-cocycle is the coboundary of a continuous `2`-cochain (`exists_continuous_d2_eq`).

The inhomogeneous cocycle `z` gives the homogeneous cochain
`(g, h, k, l) ↦ g • z (g⁻¹ h, h⁻¹ k, k⁻¹ l)` (`homogeneousCochain3`), which is a canonical cycle
(`d_homogeneousCochain3`). Its class vanishes, so it is the canonical differential of a
homogeneous `2`-cochain, which TauCeti's `cochainEquiv2` turns back into an inhomogeneous one.
The homogeneous formulas follow J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number
Fields*, 2nd ed., Springer, 2008, Ch. I, §2.
-/

namespace SectionConjecture.Foundations.HochschildSerre

open CategoryTheory TauCeti TauCeti.ContCohomology

variable (G M : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- The homogeneous form `(g, h, k, l) ↦ g • z (g⁻¹ h, h⁻¹ k, k⁻¹ l)` of a continuous
`3`-cochain, as a canonical homogeneous `3`-cochain. -/
noncomputable def homogeneousCochain3 (z : G × G × G → M) (hz : Continuous z) :
    (TopRep.homogeneousCochains (ofDiscreteModule ℤ G M)).X 3 :=
  ⟨⟨fun g ↦ ContinuousMap.curry (ContinuousMap.curry
    (⟨fun p : (G × G) × G ↦ g • z (g⁻¹ * p.1.1, p.1.1⁻¹ * p.1.2, p.1.2⁻¹ * p.2),
      by fun_prop⟩ : C((G × G) × G, M))),
    ContinuousMap.continuous_of_continuous_uncurry _ <|
      ContinuousMap.continuous_of_continuous_uncurry _ <|
        ContinuousMap.continuous_of_continuous_uncurry _ <| by
          change Continuous fun p : ((G × G) × G) × G ↦
            p.1.1.1 • z (p.1.1.1⁻¹ * p.1.1.2, p.1.1.2⁻¹ * p.1.2, p.1.2⁻¹ * p.2)
          fun_prop⟩, by
    intro g
    ext h k l m
    change g • ((g⁻¹ * h) • z ((g⁻¹ * h)⁻¹ * (g⁻¹ * k), (g⁻¹ * k)⁻¹ * (g⁻¹ * l),
      (g⁻¹ * l)⁻¹ * (g⁻¹ * m))) = h • z (h⁻¹ * k, k⁻¹ * l, l⁻¹ * m)
    simp [← mul_smul, mul_assoc]⟩

/-- A continuous inhomogeneous `3`-cocycle gives a canonical cycle. -/
theorem d_homogeneousCochain3 (z : G × G × G → M) (hz : Continuous z)
    (hc : ∀ g h k l : G, g • z (h, k, l) - z (g * h, k, l) + z (g, h * k, l) -
      z (g, h, k * l) + z (g, h, k) = 0) :
    ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G M)).d 3 4).hom
      (homogeneousCochain3 G M z hz) = 0 := by
  apply Subtype.ext
  ext a b c d e
  rw [TopRep.homogeneousCochains.d_apply]
  simp only [TopRep.hom_d_succ, TopRep.d_zero, TopRep.hom_ofHom,
    ContIntertwiningMap.sub_apply, ContRepresentation.coind₁ι_toFun,
    ContRepresentation.coind₁Map_toFun, ContinuousMap.sub_apply,
    ContinuousMap.const_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  change b • z (b⁻¹ * c, c⁻¹ * d, d⁻¹ * e) - (a • z (a⁻¹ * c, c⁻¹ * d, d⁻¹ * e) -
    (a • z (a⁻¹ * b, b⁻¹ * d, d⁻¹ * e) - (a • z (a⁻¹ * b, b⁻¹ * c, c⁻¹ * e) -
      a • z (a⁻¹ * b, b⁻¹ * c, c⁻¹ * d)))) = (0 : M)
  have h := congrArg (a • ·) (hc (a⁻¹ * b) (b⁻¹ * c) (c⁻¹ * d) (d⁻¹ * e))
  simp only [smul_add, smul_sub, smul_zero, smul_smul, mul_assoc, mul_inv_cancel_left] at h
  linear_combination (norm := abel) h

variable {G M} [LocallyCompactSpace G]

/-- **Vanishing of `H³` in inhomogeneous cochains.** If `continuousCohomology 3` of a discrete
module vanishes, every continuous inhomogeneous `3`-cocycle is the coboundary of a continuous
`2`-cochain. -/
theorem exists_continuous_d2_eq
    (h3 : Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ G M)))
    (z : G × G × G → M) (hz : Continuous z)
    (hc : ∀ g h k l : G, g • z (h, k, l) - z (g * h, k, l) + z (g, h * k, l) -
      z (g, h, k * l) + z (g, h, k) = 0) :
    ∃ b : G × G → M, Continuous b ∧
      ∀ g h k : G, g • b (h, k) - b (g * h, k) + b (g, h * k) - b (g, h) = z (g, h, k) := by
  set K := TopRep.homogeneousCochains (ofDiscreteModule ℤ G M)
  let y := K.cyclesMkOfEq (homogeneousCochain3 G M z hz) 4 (by simp)
    (d_homogeneousCochain3 G M z hz hc)
  have hy : K.homologyπ 3 y = 0 := Subsingleton.elim _ _
  rw [HomologicalComplex.homologyπ_eq_zero_iff K 3 (m := 2) (by simp)] at hy
  obtain ⟨w, hw⟩ := hy
  have hd : (K.d 2 3).hom w = homogeneousCochain3 G M z hz := by
    rw [← HomologicalComplex.iCycles_toCycles_apply]
    erw [hw]
    exact HomologicalComplex.iCycles_cyclesMkOfEq _ _ _ _ _
  obtain ⟨c, rfl⟩ := (cochainEquiv2 G M).surjective w
  refine ⟨c.val, mem_C2_iff.mp c.property, fun g h k => ?_⟩
  have e := congrArg (fun x : K.X 3 => x.val 1 g (g * h) (g * h * k)) hd
  simp only at e
  rw [d_cochainEquiv2_apply] at e
  change (1 : G) • d2 G M c.val (1⁻¹ * g, g⁻¹ * (g * h), (g * h)⁻¹ * (g * h * k)) =
    (1 : G) • z ((1 : G)⁻¹ * g, g⁻¹ * (g * h), (g * h)⁻¹ * (g * h * k)) at e
  simpa only [inv_one, one_mul, inv_mul_cancel_left, one_smul, d2_apply, mul_inv_rev,
    mul_assoc] using e

end SectionConjecture.Foundations.HochschildSerre
