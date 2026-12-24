import OAI.AlgebraicGeometry.Quotients.FiniteDescent.GeometricCubeIs
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.RelativeFinitenessIs
import OAI.AlgebraicGeometry.AbelianScheme.IsogenyQuotient.Multiplication
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.FieldMultiplicationFlat

/-!
# Finite flat torsion of an abelian scheme

For reduction on Tate modules (draft §4, `splitlocal.tex`, lines 15–23), we need the
scheme-theoretic kernel of multiplication by `p^n` even in residue characteristic `p`.
The theorem of the cube gives finiteness on geometric fibres for every positive integer.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonObj CategoryTheory.Obj

namespace SectionConjecture.AV

open OAI.AlgebraicGeometry.Quotients.FiniteDescent
open RelativeFinitenessIs.Construction.RelativeFiniteness
open OAI.ArithmeticGeometry.OrdinaryLocus.Openness.DefinitionsTorsion.Construction (torsionScheme)
open OAI.ArithmeticGeometry.OrdinaryLocus.Openness.FinitePresentation.Construction
  (torsion_isPullback)
open OAI.AlgebraicGeometry.AbelianScheme.IsogenyQuotient.Multiplication.Construction
  (multiplication_finite_flat)

/-- Finiteness of multiplication descends from the algebraic closure by properness. -/
private theorem isFinite_multiplication_over_field {K : Type} [Field K]
    (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B] [Smooth B.hom]
    [IsProper B.hom] [GeometricallyConnected B.hom] (m : ℕ) (hm : 0 < m) :
    IsFinite ((𝟙 B) ^ m).left := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have := power_isProper B m
  have : IsFinite ((Over.pullback a).map ((𝟙 B) ^ m)).left := by
    let C := (Over.pullback a).obj B
    have : Smooth C.hom := inferInstanceAs (Smooth (pullback.snd B.hom a))
    have : IsProper C.hom := inferInstanceAs (IsProper (pullback.snd B.hom a))
    have : GeometricallyConnected C.hom :=
      inferInstanceAs (GeometricallyConnected (pullback.snd B.hom a))
    have hpow : (Over.pullback a).map ((𝟙 B) ^ m) = (𝟙 C) ^ m :=
      (((Over.pullback a).homMonoidHom (X := B) (M := B)).map_pow (𝟙 B) m).trans
        (congrArg (fun f => f ^ m) ((Over.pullback a).map_id B))
    rw [hpow]
    exact CubicalMultiplicationIs.Construction.CubicalMultiplication.isFinite C
      (GeometricCubeIs.Construction.GeometricCubeIdentity.isCubical C) m hm
  exact finite_of_surjective_baseChange a ((𝟙 B) ^ m)

variable {S : Scheme.{0}} (A : Over S) [GrpObj A] [IsCommMonObj A]
  [Smooth A.hom] [IsProper A.hom] [GeometricallyConnected A.hom]

/-- Multiplication by a positive integer on an abelian scheme is finite over its target. -/
private theorem isFinite_multiplication (m : ℕ) (hm : 0 < m) :
    IsFinite ((𝟙 A) ^ m).left := by
  apply finite_power_of_field_powers A m
  intro K _ a
  let B := (Over.pullback a).obj A
  have : Smooth B.hom := inferInstanceAs (Smooth (pullback.snd A.hom a))
  have : IsProper B.hom := inferInstanceAs (IsProper (pullback.snd A.hom a))
  have : GeometricallyConnected B.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd A.hom a))
  exact isFinite_multiplication_over_field B m hm

/-- The `m`-torsion of an abelian scheme is finite flat over its base for every `m > 0`,
including when `m` is divisible by a residue characteristic. -/
theorem torsionScheme_finite_flat (m : ℕ) (hm : 0 < m) :
    IsFinite (torsionScheme A m).hom ∧ Flat (torsionScheme A m).hom := by
  have hpb := torsion_isPullback A m
  have hfin : IsFinite (torsionScheme A m).hom :=
    MorphismProperty.of_isPullback hpb (isFinite_multiplication A m hm)
  have hflat := (multiplication_finite_flat A m hfin).2.1
  exact ⟨hfin, MorphismProperty.of_isPullback hpb hflat⟩

end SectionConjecture.AV
