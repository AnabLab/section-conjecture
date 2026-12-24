import SectionConjecture.AbelianVarieties.SpecialMultiplication
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.DegreeReduction
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.MultiplicationDegree
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.FiberDimension
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.GeometricDimension

/-!
# The `p`-torsion of a geometric fibre in characteristic `p`

Draft §4, `splitlocal.tex` l.15–21: the `p`-rank `f` of the special fibre satisfies `f ≤ g`.

* `AV.card_torsion_geometric_le`: in characteristic `p`, a geometric fibre of dimension `g` of an
  abelian scheme has at most `p ^ g` points of order dividing `p`.
* `AV.topologicalKrullDim_pullback_eq_fiber`: base change along a field point `Spec K → S`
  whose field is algebraic over the residue field at its image has the dimension of that fibre.
* `AV.fiberDimension_eq`: over a connected base the fibres of an abelian scheme all have the
  same dimension.

All three come from openai/math's ordinary-locus development
(`OAI/ArithmeticGeometry/OrdinaryLocus/Openness/`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonObj CategoryTheory.Obj
open OAI.AlgebraicGeometry.Quotients.FiniteDescent
open OAI.ArithmeticGeometry.OrdinaryLocus.Openness
open DefinitionsTorsion.Construction Multiplication.Construction

namespace SectionConjecture.AV

variable {S : Scheme.{0}} (A : Over S)

/-- Base change of the fibre at `x` along an algebraic extension `K` of `κ(x)` keeps its
dimension. -/
theorem topologicalKrullDim_pullback_residueField (x : S) {K : Type} [Field K]
    [Algebra (S.residueField x) K] [Algebra.IsAlgebraic (S.residueField x) K] :
    topologicalKrullDim (pullback A.hom
      (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField x) K)) ≫
        S.fromSpecResidueField x) : Scheme) = topologicalKrullDim (A.hom.fiber x) := by
  rw [← IsHomeomorph.topologicalKrullDim_eq _
    (pullbackLeftPullbackSndIso A.hom (S.fromSpecResidueField x) _).hom.homeomorph.isHomeomorph]
  exact GeometricDimension.Construction.topologicalKrullDim_algebraic_baseChange
    (K := S.residueField x) (L := K) (A.hom.fiberToSpecResidueField x)

/-- Base change along a field point `Spec K → S` has the dimension of the fibre at its image,
when `K` is algebraic over the residue field there. -/
theorem topologicalKrullDim_pullback_eq_fiber {K : Type} [Field K] (j : Spec (.of K) ⟶ S)
    (h : letI := (S.descResidueField (Scheme.stalkClosedPointTo j)).hom.toAlgebra
      Algebra.IsAlgebraic (S.residueField (j (IsLocalRing.closedPoint K))) K) :
    topologicalKrullDim (pullback A.hom j : Scheme) =
      topologicalKrullDim (A.hom.fiber (j (IsLocalRing.closedPoint K))) := by
  let := (S.descResidueField (Scheme.stalkClosedPointTo j)).hom.toAlgebra
  have hj := (Scheme.SpecToEquivOfField K S).symm_apply_apply j
  conv_lhs => rw [← hj]
  exact topologicalKrullDim_pullback_residueField A _

/-- The field map `κ(x) → K` of a field point `Spec K → Spec R` with image `x`, through which
the ring map `R → K` factors. -/
theorem exists_descResidueField_comp {R : CommRingCat.{0}} {K : Type} [Field K]
    (f : R ⟶ CommRingCat.of K) :
    ∃ ψ : R →+* (Spec R).residueField (Spec.map f (IsLocalRing.closedPoint K)),
      ((Spec R).descResidueField (Scheme.stalkClosedPointTo (Spec.map f))).hom.comp ψ =
        f.hom := by
  have hj : Spec.map ((Spec R).descResidueField (Scheme.stalkClosedPointTo (Spec.map f))) ≫
      (Spec R).fromSpecResidueField (Spec.map f (IsLocalRing.closedPoint K)) = Spec.map f :=
    (Scheme.SpecToEquivOfField K (Spec R)).symm_apply_apply (Spec.map f)
  refine ⟨(Spec.preimage ((Spec R).fromSpecResidueField _)).hom, ?_⟩
  have h := congrArg Spec.preimage hj
  rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at h
  exact congrArg CommRingCat.Hom.hom h

variable [GrpObj A] [IsCommMonObj A] [IsProper A.hom] [Smooth A.hom] [GeometricallyConnected A.hom]

/-- Over a preconnected base, the fibres of an abelian scheme have the same dimension. -/
theorem topologicalKrullDim_fiber_eq [PreconnectedSpace S] (x y : S) :
    topologicalKrullDim (A.hom.fiber x) = topologicalKrullDim (A.hom.fiber y) :=
  (FiberDimension.Construction.isLocallyConstant_fiberKrullDim A).apply_eq_of_preconnectedSpace
    x y

/-- Every fibre of an abelian scheme has finite dimension. -/
theorem exists_topologicalKrullDim_fiber (x : S) :
    ∃ g : ℕ, topologicalKrullDim (A.hom.fiber x) = g :=
  GeometricDimension.Construction.exists_nat_dimension_fiber_group A x

variable {F : Type} [Field F] [IsAlgClosed F] (t : Spec (.of F) ⟶ S)

/-- In characteristic `p`, a geometric fibre of dimension `g` has at most `p ^ g` points of
order dividing `p`: `A₀[p](F) ≅ (ℤ/p)^f` with `f ≤ g` (D. Mumford, *Abelian Varieties*,
2nd ed., 1974, §15). openai/math proves it through the degree `p ^ (2g)` of `[p]`. -/
theorem card_torsion_geometric_le (p : ℕ) [Fact p.Prime] [CharP F p] (g : ℕ)
    (hg : topologicalKrullDim (pullback A.hom t : Scheme) = g) :
    Nat.card {x : Over.mk t ⟶ A // x ^ p = 1} ≤ p ^ g := by
  let B := (Over.pullback t).obj A
  have : IsProper B.hom := inferInstanceAs (IsProper (pullback.snd A.hom t))
  have : Smooth B.hom := inferInstanceAs (Smooth (pullback.snd A.hom t))
  have : GeometricallyConnected B.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd A.hom t))
  have hp := (Fact.out : p.Prime).pos
  have : IsFinite (multiplicationMap B p).left :=
    CubicalMultiplicationIs.Construction.CubicalMultiplication.isFinite B
      (GeometricCubeIs.Construction.GeometricCubeIdentity.isCubical B) p hp
  have : IsFinite (torsionScheme B p).hom := MorphismProperty.of_isPullback
    (FinitePresentation.Construction.torsion_isPullback B p) this
  have hcard : Nat.card {x : Over.mk t ⟶ A // x ^ p = 1} =
      Nat.card {x : Over.mk (𝟙 (Spec (.of F))) ⟶ B // x ^ p = 1} := by
    rw [← Nat.card_congr (torsionPointsEquiv A p (Over.mk t)),
      ← Nat.card_congr (torsionPointsEquiv B p _)]
    refine Nat.card_congr ((Equiv.trans ?_ ((Over.mapPullbackAdj t).homEquiv _ _)).trans
      (Iso.homCongr (Iso.refl _) (BaseChange.Construction.torsionBaseChangeIso t A p)))
    exact Iso.homCongr (Over.isoMk (Iso.refl _) (by simp)) (Iso.refl _)
  rw [hcard]
  exact DegreeReduction.Construction.torsionPointCard_le_of_multiplication_degree p B g hg
    (MultiplicationDegree.Construction.multiplication_finrank_eq_power_dimension B p hp g hg)

end SectionConjecture.AV
