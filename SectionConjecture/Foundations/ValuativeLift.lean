import Mathlib.AlgebraicGeometry.ValuativeCriterion
import OAI.NumberTheory.ShaAV.Statement.Spec

/-!
# Lifting points over a valuation ring

The existence part of the valuative criterion for a proper scheme over a field,
expressed in the category of schemes over that field.
-/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory

/-- A point of a proper scheme over the fraction field of a valuation ring extends
to a point over the valuation ring. -/
theorem exists_valuativeLift {K F : Type} [Field K] [Field F] [Algebra K F]
    {X : Over (Spec (.of K))} [IsProper X.hom]
    (W : ValuationSubring F) [Algebra K W] [IsScalarTower K W F] (x : SAV.spec K F ⟶ X) :
    ∃ l : SAV.spec K W ⟶ X, SAV.specMap (IsScalarTower.toAlgHom K W F) ≫ l = x := by
  have hp : ValuativeCriterion X.hom := by
    have h : IsProper X.hom := inferInstance
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  let sq : ValuativeCommSq X.hom :=
    { R := W
      K := F
      i₁ := x.left
      i₂ := (SAV.spec K W).hom
      commSq := ⟨x.w.trans (SAV.specMap (IsScalarTower.toAlgHom K W F)).w.symm⟩ }
  obtain ⟨l, hl, hb⟩ := (hp.existence sq).exists_lift
  exact ⟨Over.homMk l hb, Over.OverMorphism.ext hl⟩

end SectionConjecture
