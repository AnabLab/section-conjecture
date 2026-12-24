import SectionConjecture.AbelianVarieties.Tate
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.GeometricCubeIs
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.FieldMultiplicationFlat
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.ProperPointLifting
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.BaseChange
import OAI.AlgebraicGeometry.AbelianScheme.IsogenyQuotient.AlgebraicallyClosedFinitePoints

/-!
# Torsion points of a geometric fibre

Draft §4, `splitlocal.tex` lines 15–23. The levels of the special fibre have
`(p ^ n) ^ r` points for a fixed `r`, even in characteristic `p`. Extending
the algebraically closed field of the geometric point preserves these counts.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti
open scoped MonObj CategoryTheory.Obj
open OAI.AlgebraicGeometry.Quotients.FiniteDescent
open OAI.ArithmeticGeometry.OrdinaryLocus.Openness
open DefinitionsTorsion.Construction Multiplication.Construction
open OAI.AlgebraicGeometry.AbelianScheme.IsogenyQuotient.AlgebraicallyClosedFinitePoints.Construction

namespace SectionConjecture.AV

variable {S : Scheme.{0}} (A : Over S) [GrpObj A]

private theorem card_torsion_comp {T U : Scheme.{0}} (t : T ⟶ S) (u : U ⟶ T) (m : ℕ) :
    Nat.card {x : Over.mk (u ≫ t) ⟶ A // x ^ m = 1} =
      Nat.card (Over.mk u ⟶ torsionScheme ((Over.pullback t).obj A) m) := by
  rw [← Nat.card_congr (torsionPointsEquiv A m (Over.mk (u ≫ t)))]
  exact Nat.card_congr (((Over.mapPullbackAdj t).homEquiv (Over.mk u) (torsionScheme A m)).trans
    (Iso.homCongr (Iso.refl _) (BaseChange.Construction.torsionBaseChangeIso t A m)))

private theorem card_torsion_fibre {T : Scheme.{0}} (t : T ⟶ S) (m : ℕ) :
    Nat.card {x : Over.mk t ⟶ A // x ^ m = 1} =
      Nat.card (Over.mk (𝟙 T) ⟶ torsionScheme ((Over.pullback t).obj A) m) := by
  have h := card_torsion_comp A t (𝟙 T) m
  rw [Category.id_comp] at h
  exact h

variable [IsCommMonObj A] [IsProper A.hom] [Smooth A.hom] [GeometricallyConnected A.hom]
  {F K : Type} [Field F] [IsAlgClosed F] [Field K] (t : Spec (.of F) ⟶ S)

private theorem finite_torsion_and_divisible (m : ℕ) (hm : 0 < m) :
    let B := (Over.pullback t).obj A
    IsFinite (torsionScheme B m).hom ∧
      Function.Surjective (fun x : Additive (Over.mk (𝟙 (Spec (.of F))) ⟶ B) => m • x) := by
  intro B
  have : IsProper B.hom := inferInstanceAs (IsProper (pullback.snd A.hom t))
  have : Smooth B.hom := inferInstanceAs (Smooth (pullback.snd A.hom t))
  have : GeometricallyConnected B.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd A.hom t))
  have hfin : IsFinite (multiplicationMap B m).left :=
    CubicalMultiplicationIs.Construction.CubicalMultiplication.isFinite B
      (GeometricCubeIs.Construction.GeometricCubeIdentity.isCubical B) m hm
  refine ⟨MorphismProperty.of_isPullback
    (FinitePresentation.Construction.torsion_isPullback B m) hfin, ?_⟩
  have : Surjective (multiplicationMap B m).left :=
    (FieldMultiplicationFlat.Construction.surjective_flat_multiplication_of_isFinite B m).1
  intro s
  obtain ⟨a, ha⟩ := ProperPointLifting.Construction.exists_point_lift_of_proper_surjective
    (multiplicationMap B m) s.toMul
  unfold multiplicationMap at ha
  rw [MonObj.comp_pow, Category.comp_id] at ha
  exact ⟨Additive.ofMul a, Additive.toMul.injective ha⟩

/-- The number of geometric `p^n`-torsion points is `(p ^ n) ^ r` for a single
exponent `r` in every characteristic (draft §4, `splitlocal.tex` lines 15–23). -/
theorem card_pow_torsion_geometric (p : ℕ) [Fact p.Prime] :
    ∃ r : ℕ, ∀ n : ℕ, Nat.card {x : Over.mk t ⟶ A // x ^ (p ^ n) = 1} = (p ^ n) ^ r := by
  let B := (Over.pullback t).obj A
  let P := Over.mk (𝟙 (Spec (.of F)))
  let M := Additive (P ⟶ B)
  obtain ⟨hfin, hd⟩ := finite_torsion_and_divisible A t p (Fact.out : p.Prime).pos
  let e (n : ℕ) : TateModuleLevel p M n ≃ (P ⟶ torsionScheme B (p ^ n)) :=
    (Equiv.subtypeEquivRight fun _ => AddSubgroup.torsionBy.nsmul_iff).trans
      (torsionPointsEquiv B (p ^ n) P).symm
  have : Finite (P ⟶ torsionScheme B (p ^ 1)) := by
    rw [pow_one]
    exact finite_fieldPoints_of_isFinite (torsionScheme B p) (𝟙 _)
  obtain ⟨r, hr⟩ := card_levels hd (Finite.of_equiv _ (e 1).symm)
  refine ⟨r, fun n => ?_⟩
  rw [card_torsion_fibre, ← Nat.card_congr (e n), hr]

/-- Extending the field of a geometric point preserves the number of `m`-torsion
points, including when the torsion scheme is nonreduced. -/
theorem card_torsion_geometric_extension (u : Spec (.of K) ⟶ Spec (.of F)) (m : ℕ)
    (hm : 0 < m) :
    Nat.card {x : Over.mk (u ≫ t) ⟶ A // x ^ m = 1} =
      Nat.card {x : Over.mk t ⟶ A // x ^ m = 1} := by
  let T := torsionScheme ((Over.pullback t).obj A) m
  have : IsFinite T.hom := (finite_torsion_and_divisible A t m hm).1
  rw [card_torsion_comp, card_torsion_fibre]
  exact (Nat.card_congr (Equiv.ofBijective _
    (algebraicallyClosed_quasiFinite_points_bijective T u))).symm

end SectionConjecture.AV
