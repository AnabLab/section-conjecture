import SectionConjecture.AbelianVarieties.SpecialMultiplication
import SectionConjecture.Standard.TorsionLevelRank
import OAI.AlgebraicGeometry.Picard.Homomorphisms.GroupDescent

/-!
# Rational points of the multiplication kernel

Finite homomorphisms in both directions preserve the number of points killed by `p`.
This number determines the group of rational points of the kernel of `[p^n]`, including
when the kernel scheme is nonreduced.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory TauCeti
open scoped MonObj CategoryTheory.Obj
open OAI.AlgebraicGeometry.Picard.Homomorphisms
open Kernel.Construction (kernelScheme kernelInclusion kernelScheme_isPullback kernelScheme_universal)
open OAI.ArithmeticGeometry.OrdinaryLocus.Openness.DefinitionsTorsion.Construction
  (torsionPointsEquiv)
open OAI.ArithmeticGeometry.OrdinaryLocus.Openness.Multiplication.Construction
  (finite_fieldPoints_of_isFinite)

namespace SectionConjecture.Standard.MultiplicativeTorsion

variable {k : Type} [Field k] [IsAlgClosed k]

private theorem finite_ker_points {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B]
    (u : A ⟶ B) [IsMonHom u] [IsFinite u.left] :
    Finite (IsMonHom.monoidHom u (Over.mk (𝟙 (Spec (.of k))))).toAdditive.ker := by
  let P := Over.mk (𝟙 (Spec (.of k)))
  have h := (kernelScheme_isPullback u).map (Over.forget (Spec (.of k)))
  have : IsFinite (kernelScheme u).hom :=
    MorphismProperty.of_isPullback (P := @IsFinite) h (inferInstanceAs (IsFinite u.left))
  have : Finite (P ⟶ kernelScheme u) := finite_fieldPoints_of_isFinite (kernelScheme u) (𝟙 _)
  let φ := (IsMonHom.monoidHom u P).toAdditive
  have hlift (x : φ.ker) : ∃ y : P ⟶ kernelScheme u, y ≫ kernelInclusion u = x.val.toMul :=
    ((kernelScheme_universal u P x.val.toMul).mp (AddMonoidHom.mem_ker.mp x.property)).exists
  choose i hi using hlift
  refine Finite.of_injective i fun x y hxy => Subtype.ext (Additive.toMul.injective ?_)
  rw [← hi x, ← hi y, hxy]

variable (B : Over (Spec (.of k))) [GrpObj B] [IsCommMonObj B]

private def levelEquivPoints (p n : ℕ) :
    TateModuleLevel p (Additive (Over.mk (𝟙 (Spec (.of k))) ⟶ B)) n ≃
      {x : Over.mk (𝟙 (Spec (.of k))) ⟶ B // x ^ (p ^ n) = 1} :=
  Equiv.subtypeEquivRight fun _ => AddSubgroup.torsionBy.nsmul_iff

variable [IsProper B.hom] [Smooth B.hom] [GeometricallyConnected B.hom]

private theorem exists_level_cards (p : ℕ) [Fact p.Prime] :
    ∃ r : ℕ, Nat.card {x : 𝟙_ (Over (Spec (.of k))) ⟶ B // x ^ p = 1} = p ^ r ∧
      ∀ n, Nat.card (TateModuleLevel p (Additive (Over.mk (𝟙 (Spec (.of k))) ⟶ B)) n) =
        (p ^ n) ^ r := by
  obtain ⟨r, hr⟩ := AV.card_pow_torsion_geometric B (𝟙 (Spec (.of k))) p
  refine ⟨r, ?_, fun n => (Nat.card_congr (levelEquivPoints B p n)).trans (hr n)⟩
  have h := hr 1
  rw [pow_one] at h
  exact h

variable {p : ℕ} [Fact p.Prime] {f : ℕ}

variable {B} in
/-- Finite homomorphisms in both directions preserve the `p`-rank. This gives the isogeny
invariance used for the dual variety in the draft (`intnorms.tex`, lines 113–126, and
`splitlocal.tex`, lines 197–199). -/
theorem card_eq_of_finite_homs {A : Over (Spec (.of k))} [GrpObj A] [IsCommMonObj A]
    [IsProper A.hom] [Smooth A.hom] [GeometricallyConnected A.hom]
    (u : A ⟶ B) (v : B ⟶ A) [IsMonHom u] [IsFinite u.left] [IsMonHom v] [IsFinite v.left]
    (hf : Nat.card {x : 𝟙_ (Over (Spec (.of k))) ⟶ A // x ^ p = 1} = p ^ f) :
    Nat.card {x : 𝟙_ (Over (Spec (.of k))) ⟶ B // x ^ p = 1} = p ^ f := by
  obtain ⟨a, ha, hA⟩ := exists_level_cards A p
  obtain ⟨b, hb, hB⟩ := exists_level_cards B p
  have hab : a = b := le_antisymm
    (rank_le_of_finite_ker hA hB _ (finite_ker_points u))
    (rank_le_of_finite_ker hB hA _ (finite_ker_points v))
  rw [hb, ← hab, ← ha, hf]

attribute [local instance] GroupDescent.Construction.groupHom_pow_isMonHom

/-- The rational points of the kernel of `[p^n]` form a product of `f` cyclic groups of
order `p^n`. On the dual variety this gives the character group for the multiplicative
torsion in the draft (`splitlocal.tex`, lines 197–199, and `intnorms.tex`, lines 113–126). -/
theorem nonempty_kernel_point_equiv
    (hB : Nat.card {x : 𝟙_ (Over (Spec (.of k))) ⟶ B // x ^ p = 1} = p ^ f) (n : ℕ) :
    Nonempty ((Over.mk (𝟙 (Spec (.of k))) ⟶ kernelScheme ((𝟙 B) ^ (p ^ n))) ≃*
      Multiplicative (Fin f → ZMod (p ^ n))) := by
  obtain ⟨r, hr, h⟩ := exists_level_cards B p
  have hrf : r = f := Nat.pow_right_injective (Fact.out : p.Prime).two_le (hr.symm.trans hB)
  subst r
  obtain ⟨e⟩ := nonempty_level_equiv h n
  let P := Over.mk (𝟙 (Spec (.of k)))
  let j : Additive (P ⟶ kernelScheme ((𝟙 B) ^ (p ^ n))) ≃+
      TateModuleLevel p (Additive (P ⟶ B)) n :=
    { toEquiv := (torsionPointsEquiv B (p ^ n) P).trans (levelEquivPoints B p n).symm
      map_add' x y := Subtype.ext (MonObj.mul_comp x.toMul y.toMul
        (kernelInclusion ((𝟙 B) ^ (p ^ n)))) }
  exact ⟨AddEquiv.toMultiplicativeRight (j.trans e)⟩

end SectionConjecture.Standard.MultiplicativeTorsion
