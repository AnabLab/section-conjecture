import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction

/-!
# Yoneda products for an ambidextrous adjunction

The two Ext adjunctions relate the pairings for an induced module and for the
original module, as in Milne's use of Shapiro in the proof of Theorem 1.8.
-/

namespace SectionConjecture.Standard

open CategoryTheory Abelian Limits

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B] [Abelian A]
  [Abelian B] [HasExt.{w₁} A] [HasExt.{w₂} B]
  {F : A ⥤ B} {R : B ⥤ A} [F.Additive] [R.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  (l : F ⊣ R) (r : R ⊣ F)

variable {Z C : B} {n : ℕ}

/-- Transfer on Ext for an ambidextrous exact adjunction. Apply the left adjoint to
the extension, then use the unit of the right adjunction and the counit of the left
adjunction to change its endpoints. -/
noncomputable def extTransfer :
    Ext (R.obj Z) (R.obj C) n →+ Ext Z C n :=
  ((Ext.mk₀ (r.unit.app Z)).precomp C (zero_add n)).comp
    (l.extEquiv (X := R.obj Z) (Y := C) (n := n)).symm.toAddMonoidHom

/-- The transfer first uses the inverse Ext adjunction, then precomposes with the unit. -/
theorem extTransfer_apply (e : Ext (R.obj Z) (R.obj C) n) :
    extTransfer l r e = (Ext.mk₀ (r.unit.app Z)).comp
      ((e.mapExactFunctor F).comp (Ext.mk₀ (l.counit.app C)) (add_zero n)) (zero_add n) :=
  rfl

/-- Shapiro transports the Yoneda pairing through transfer
(Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, proof of Theorem 1.8). -/
theorem extTransfer_shapiro_comp {M : A} {a b : ℕ} (y : Ext Z (F.obj M) a)
    (x : Ext (F.obj M) C b) (h : a + b = n) :
    extTransfer l r ((r.extEquiv.symm y).comp (l.extEquiv x) h) = y.comp x h := by
  change (Ext.mk₀ (r.unit.app Z)).comp
    (l.extEquiv.symm ((r.extEquiv.symm y).comp (l.extEquiv x) h)) (zero_add n) = _
  rw [l.extEquiv_symm_naturality_left, AddEquiv.symm_apply_apply,
    ← Ext.comp_assoc _ _ _ (zero_add a) h (by omega)]
  change (r.extEquiv (r.extEquiv.symm y)).comp x h = _
  rw [AddEquiv.apply_symm_apply]

/-- Transfer after restriction acts through the composite of the unit and the
counit on the source. -/
theorem extTransfer_mapExactFunctor (e : Ext Z C n) :
    extTransfer l r (e.mapExactFunctor R) =
      (Ext.mk₀ (r.unit.app Z ≫ l.counit.app Z)).comp e (zero_add n) := by
  rw [extTransfer_apply, ← Ext.comp_mapExactFunctor,
    Ext.mapExactFunctor_comp_mk₀_natTransApp e l.counit, Ext.id_mapExactFunctor,
    Ext.mk₀_comp_mk₀_assoc]

/-- If the unit followed by trace is multiplication by an index, so is
transfer after restriction. -/
theorem extTransfer_mapExactFunctor_of_trace (d : ℕ)
    (htrace : r.unit.app Z ≫ l.counit.app Z = d • 𝟙 Z) (e : Ext Z C n) :
    extTransfer l r (e.mapExactFunctor R) = d • e := by
  rw [extTransfer_mapExactFunctor, htrace]
  let f : (Z ⟶ Z) →+ Ext Z C n :=
    (e.postcomp Z (zero_add n)).comp Ext.addEquiv₀.symm.toAddMonoidHom
  change f (d • 𝟙 Z) = d • e
  rw [map_nsmul]
  exact congrArg (d • ·) (Ext.mk₀_id_comp e)

end SectionConjecture.Standard
