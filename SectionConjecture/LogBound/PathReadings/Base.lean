import SectionConjecture.LogBound.PathLifts.Nominated
import SectionConjecture.LogBound.MarkedCentres.Receivers

/-!
# Arithmetic coordinates of a nominated marking

Proposition 12.1 and §12.3. Keep the original algebraic
closure when changing the point from one projection to the other.
-/

namespace SectionConjecture.LogBound.PathReadings

noncomputable section

open SAV AV CategoryTheory AlgebraicGeometry Limits
open OAI.NumberTheory.Transcendence PeriodBounds.ExactCosts
open Projection Projection.Geometry Counterexample.Coordinates
open scoped MonObj
attribute [local instance] completedAlgebra pullbackGrpObj

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} (P : Projector G p)

/-- The algebra structure fixed by the chosen projector. -/
abbrev base : Algebra P.F k := P.incl.toAlgebra

attribute [local instance] base

/-- Identify the two objects with source Spec k using the
specified embedding of the field of definition. -/
def specIso : spec P.F k ≅ (Over.map (ground P)).obj (spec k k) :=
  Over.isoMk (Iso.refl _) (by
    rw [Iso.refl_hom, Category.id_comp]
    exact spec_map_comp_eq (show (algebraMap k k).comp P.incl = P.incl from RingHom.ext fun _ => rfl))

/-- Arithmetic coordinates of the projected abelian variety
over the original algebraic closure. -/
def arithmetic : (target P).Point k ≃+ P.A.Point k where
  toFun x := Additive.ofMul ((specIso P).hom ≫
    ((Over.mapPullbackAdj (ground P)).homEquiv _ _).symm (Additive.toMul x))
  invFun y := Additive.ofMul (((Over.mapPullbackAdj (ground P)).homEquiv _ _)
    ((specIso P).inv ≫ Additive.toMul y))
  left_inv x := by
    change ((Over.mapPullbackAdj (ground P)).homEquiv _ _)
        ((specIso P).inv ≫ (specIso P).hom ≫
          ((Over.mapPullbackAdj (ground P)).homEquiv _ _).symm (Additive.toMul x)) =
      Additive.toMul x
    rw [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  right_inv y := by
    change (specIso P).hom ≫
        ((Over.mapPullbackAdj (ground P)).homEquiv _ _).symm
          (((Over.mapPullbackAdj (ground P)).homEquiv _ _)
            ((specIso P).inv ≫ Additive.toMul y)) = Additive.toMul y
    rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]
  map_add' a b := by
    change (specIso P).hom ≫ ((Over.mapPullbackAdj (ground P)).homEquiv _ _).symm
      (Additive.toMul a * Additive.toMul b) = _
    rw [pullbackGrpObj_mul, MonObj.comp_mul]
    rfl

/-- The underlying scheme map is the first projection of
the base change. -/
theorem arithmetic_left (y : (target P).Point k) :
    (Additive.toMul (arithmetic P y)).left =
      (Additive.toMul y).left ≫ pullback.fst P.A.sch.hom (ground P) := by
  change ((specIso P).hom ≫ _).left = _
  rw [Over.comp_left, pullback_homEquiv_symm_left]
  exact Category.id_comp _

end
end SectionConjecture.LogBound.PathReadings
