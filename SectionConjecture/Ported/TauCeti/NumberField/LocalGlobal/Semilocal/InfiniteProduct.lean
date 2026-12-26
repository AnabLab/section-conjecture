/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import SectionConjecture.Ported.TauCeti.NumberField.LocalGlobal.Semilocal.InfiniteAdele
public import SectionConjecture.Ported.TauCeti.NumberField.Global.Adeles.InfiniteBaseChange
import all SectionConjecture.Ported.TauCeti.NumberField.Global.Adeles.InfiniteBaseChange
public import SectionConjecture.Ported.TauCeti.NumberField.Global.Adeles.ComponentActions
public import SectionConjecture.Ported.TauCeti.Algebra.TensorProduct.BaseChangeAut

/-!
# The equivariant product decomposition at infinity

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, files
`TauCeti/NumberTheory/NumberField/LocalGlobal/Semilocal/InfiniteAdele.lean`,
`TauCeti/NumberTheory/NumberField/Global/Adeles/InfiniteBaseChange.lean`.
The earlier port defines the component maps. This adds their product, its Galois action
and the two evaluation lemmas for grouping places by restriction to the base field.
The `import all` unfolds `infiniteAdelePiLiesOverEquiv` so that both coordinate
formulas hold by definition.
-/

public noncomputable section

open NumberField
open scoped TensorProduct NumberField.LiesOver

namespace TauCeti.GlobalNumberFields

section

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

variable {K L} in
/-- The family at `v` of a grouped infinite adele consists of its components above `v`. -/
@[simp]
theorem infiniteAdelePiLiesOverEquiv_apply (a : InfiniteAdeleRing L) (v : InfinitePlace K)
    (w : {w : InfinitePlace L // w.LiesOver v}) :
    infiniteAdelePiLiesOverEquiv K L a v w = a w.1 :=
  (rfl)

variable {K L} in
/-- Ungrouping reads the component at a place `w` of `L` off the family at the place below `w`. -/
@[simp]
theorem infiniteAdelePiLiesOverEquiv_symm_apply
    (a : (v : InfinitePlace K) → (w : {w : InfinitePlace L // w.LiesOver v}) → w.1.Completion)
    (w : InfinitePlace L) :
    (infiniteAdelePiLiesOverEquiv K L).symm a w =
      a (w.comap (algebraMap K L)) ⟨w, inferInstance⟩ :=
  (rfl)

end

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

variable (K L) in
/-- **The infinite adeles are the product of the semi-local algebras.** Grouping the infinite
places of `L` by the infinite place of `K` below them (`infiniteAdelePiLiesOverEquiv`), the
semi-local components identify the infinite adeles of `L` with `∏_v K_v ⊗[K] L`, the product
over the infinite places `v` of `K`. -/
def infiniteAdeleSemilocalEquiv :
    InfiniteAdeleRing L ≃+* ∀ v : InfinitePlace K, v.Completion ⊗[K] L :=
  (infiniteAdelePiLiesOverEquiv K L).trans
    (RingEquiv.piCongrRight fun v ↦ (infiniteSemilocalEquiv L v).symm.toRingEquiv)

/-- The component at `v` of `infiniteAdeleSemilocalEquiv` is the semi-local component above
`v`. -/
@[simp]
theorem infiniteAdeleSemilocalEquiv_apply (a : InfiniteAdeleRing L) (v : InfinitePlace K) :
    infiniteAdeleSemilocalEquiv K L a v = infiniteAdeleSemilocalHom L v a := by
  simp [infiniteAdeleSemilocalEquiv, infiniteAdeleSemilocalHom_apply, funext_iff]

/-- The inverse of `infiniteAdeleSemilocalEquiv` reads the component at a place `w` of `L` off the
semi-local factor at the place below `w`. -/
@[simp]
theorem infiniteAdeleSemilocalEquiv_symm_apply (y : ∀ v : InfinitePlace K, v.Completion ⊗[K] L)
    (w : InfinitePlace L) :
    (infiniteAdeleSemilocalEquiv K L).symm y w = infiniteSemilocalEquiv L
      (w.comap (algebraMap K L)) (y (w.comap (algebraMap K L))) ⟨w, inferInstance⟩ := by
  simp [infiniteAdeleSemilocalEquiv]

/-- **The Galois action on the semi-local decomposition.** Under `infiniteAdeleSemilocalEquiv`,
the Galois action of `σ ∈ Aut(L/K)` on infinite adeles applies the base change `id ⊗ σ` to each
semi-local factor `K_v ⊗[K] L`. -/
theorem infiniteAdeleSemilocalEquiv_infiniteAdeleGaloisAction (σ : L ≃ₐ[K] L)
    (a : InfiniteAdeleRing L) (v : InfinitePlace K) :
    infiniteAdeleSemilocalEquiv K L (infiniteAdeleGaloisAction K L σ a) v =
      Algebra.TensorProduct.baseChangeAutHom v.Completion L σ
        (infiniteAdeleSemilocalEquiv K L a v) := by
  rw [infiniteAdeleSemilocalEquiv_apply, infiniteAdeleGaloisAction_apply,
    infiniteAdeleSemilocalHom_infiniteAdeleEquiv, infiniteAdeleSemilocalEquiv_apply]
  induction infiniteAdeleSemilocalHom L v a using TensorProduct.inductionOn with
  | tmul b x => simp
  | add y z hy hz => simp only [map_add, hy, hz]

end TauCeti.GlobalNumberFields
