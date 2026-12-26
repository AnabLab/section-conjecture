/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Semilocal
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Extension

/-!
# Base change of infinite adeles

Ported from the TauCetiProject/TauCeti repository at
`e344229b94d169168c4cc1a09eaaf5f207ec1afc`, file
`TauCeti/NumberTheory/NumberField/Global/Adeles/InfiniteBaseChange.lean`.
Only the algebraic comparison used in Galois descent is included.

For number fields `L/K`, the canonical map `K∞ ⊗[K] L → L∞` is bijective.
This assembles the semilocal decompositions via `TensorProduct.piLeft`, including
the real-to-complex factors of local degree two.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, Proposition (8.3).
-/

public section
noncomputable section

open NumberField NumberField.InfinitePlace
open scoped TensorProduct NumberField.LiesOver InfiniteAdeleExtension

namespace TauCeti.GlobalNumberFields

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

-- The diagonal `K`-action on the infinite adeles of `L` is the composite through `L`.
private local instance (priority := 50) : Algebra K (InfiniteAdeleRing L) :=
  inferInstanceAs (Algebra K ((w : InfinitePlace L) → w.Completion))

private local instance (priority := 50) : IsScalarTower K L (InfiniteAdeleRing L) :=
  inferInstanceAs (IsScalarTower K L ((w : InfinitePlace L) → w.Completion))

private local instance (priority := 50) :
    IsScalarTower K (InfiniteAdeleRing K) (InfiniteAdeleRing L) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [algebraMap_infiniteAdeleExtensionAlgebra]
    exact (infiniteAdeleExtension_algebraMap K L x).symm

/-- The scalar-extension map of infinite adeles, using the completion maps at the places above
each base place. -/
def infiniteAdeleBaseChangeHom :
    InfiniteAdeleRing K ⊗[K] L →ₐ[InfiniteAdeleRing K] InfiniteAdeleRing L :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _)
    (IsScalarTower.toAlgHom K L (InfiniteAdeleRing L)) fun _ _ ↦ .all _ _

/-- On pure tensors, the base-change map multiplies the extended adele by the diagonal field
element. -/
@[simp]
theorem infiniteAdeleBaseChangeHom_tmul (a : InfiniteAdeleRing K) (x : L) :
    infiniteAdeleBaseChangeHom K L (a ⊗ₜ x) =
      infiniteAdeleExtension K L a * algebraMap L (InfiniteAdeleRing L) x := by
  simp [infiniteAdeleBaseChangeHom, Algebra.ofId_apply,
    algebraMap_infiniteAdeleExtensionAlgebra]

/-- **Infinite adeles grouped by places of the base field.** The infinite adeles of `L` are the
product over the infinite places `v` of `K` of the families of components at the places of `L`
above `v`. -/
def infiniteAdelePiLiesOverEquiv :
    InfiniteAdeleRing L ≃+*
      ((v : InfinitePlace K) → (w : {w : InfinitePlace L // w.LiesOver v}) → w.1.Completion) where
  toFun a _ w := a w.1
  invFun a w := a (w.comap (algebraMap K L)) ⟨w, inferInstance⟩
  left_inv _ := rfl
  right_inv a := by
    funext v ⟨w, hw⟩
    have := hw
    have h := InfinitePlace.LiesOver.comap_eq w v
    subst v
    rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable [NumberField K] [NumberField L]

open scoped Classical in
private def baseChangeLinearEquiv :
    InfiniteAdeleRing K ⊗[K] L ≃ₗ[K] InfiniteAdeleRing L :=
  (TensorProduct.piLeft K L (fun v : InfinitePlace K ↦ v.Completion)).trans
    ((LinearEquiv.piCongrRight fun v ↦
      (infiniteSemilocalEquiv L v).toLinearEquiv.restrictScalars K).trans
        ((infiniteAdelePiLiesOverEquiv K L).toAddEquiv.toLinearEquiv fun _ _ ↦ rfl).symm)

private theorem baseChangeLinearEquiv_apply (t : InfiniteAdeleRing K ⊗[K] L) :
    baseChangeLinearEquiv K L t = infiniteAdeleBaseChangeHom K L t := by
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    funext w
    rw [infiniteAdeleBaseChangeHom_tmul]
    -- The finite-product tensor equivalence and regrouping are implementation maps;
    -- reduce their component projections before applying the public semilocal formula.
    change infiniteSemilocalEquiv L (w.comap (algebraMap K L))
      (a (w.comap (algebraMap K L)) ⊗ₜ x) ⟨w, inferInstance⟩ = _
    rw [infiniteSemilocalEquiv_tmul]
    -- Product evaluation in the infinite-adele type synonym does not rewrite by `Pi.mul_apply`.
    change _ = (infiniteAdeleExtension K L a) w *
      (algebraMap L (InfiniteAdeleRing L) x) w
    rw [infiniteAdeleExtension_apply, InfiniteAdeleRing.algebraMap_apply]
    rfl
  | add t u ht hu => simp [ht, hu]

/-- The archimedean semilocal decompositions assemble to a bijective base-change map. -/
theorem infiniteAdeleBaseChangeHom_bijective :
    Function.Bijective (infiniteAdeleBaseChangeHom K L) := by
  have h : ⇑(baseChangeLinearEquiv K L) = ⇑(infiniteAdeleBaseChangeHom K L) :=
    funext (baseChangeLinearEquiv_apply K L)
  rw [← h]
  exact (baseChangeLinearEquiv K L).bijective

end TauCeti.GlobalNumberFields
