import SectionConjecture.PartI.MetroTower
import SectionConjecture.Standard.ModelMorphism

/-!
# The transition maps of the tower of covers

For a tower `𝒞 : CoverTower f p` (#691) and `n ≤ m`, the morphism of models `C_m → C_n` extending
the inclusion of function fields `F_n ⊆ F_m` (`coverField_monotone`). It is the unique morphism
compatible with the generic points (`Standard.exists_unique_model_hom`), lies over `X`, and the
transition maps are functorial. The norm compatibility of the classes `c_n` (draft §5,
splitglobal.tex l.169–171, step G3, #704) uses the Jacobian norms `π_*` (#581) along these maps.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory

variable {K F : Type} [Field K] [Field F] [Algebra K F]

namespace CoverTower

variable {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)

variable (f p) in
/-- The inclusion `F_n ⊆ F_m` of the function fields of the covers, for `n ≤ m`, as a map of
`K`-algebras. -/
def fieldInclusion {n m : ℕ} (h : n ≤ m) : coverField f p n →ₐ[K] coverField f p m :=
  (IntermediateField.inclusion (coverField_monotone f p h)).restrictScalars K

omit [Fact p.Prime] in
theorem fieldInclusion_refl (n : ℕ) : fieldInclusion f p (le_refl n) = AlgHom.id K _ :=
  AlgHom.ext fun _ ↦ rfl

omit [Fact p.Prime] in
theorem fieldInclusion_trans {n m k : ℕ} (h₁ : n ≤ m) (h₂ : m ≤ k) :
    (fieldInclusion f p h₂).comp (fieldInclusion f p h₁) = fieldInclusion f p (h₁.trans h₂) :=
  AlgHom.ext fun x ↦
    IntermediateField.inclusion_inclusion (coverField_monotone f p h₁) (coverField_monotone f p h₂) x

omit [Fact p.Prime] in
theorem fieldInclusion_comp_toAlgHom {n m : ℕ} (h : n ≤ m) :
    (fieldInclusion f p h).comp (IsScalarTower.toAlgHom K F (coverField f p n)) =
      IsScalarTower.toAlgHom K F (coverField f p m) :=
  AlgHom.ext fun _ ↦ rfl

/-- **The transition map** `C_m → C_n` for `n ≤ m`: the morphism of models extending
`F_n ⊆ F_m`. -/
def transition {n m : ℕ} (h : n ≤ m) : (𝒞.C m).toOver ⟶ (𝒞.C n).toOver :=
  (Standard.exists_unique_model_hom (𝒞.C m) (𝒞.C n) (𝒞.ηC m) ⟨𝒞.flat_ηC m, 𝒞.mono_ηC m⟩
    (𝒞.ηC n) ⟨𝒞.flat_ηC n, 𝒞.mono_ηC n⟩ (fieldInclusion f p h)).exists.choose

/-- The transition map is compatible with the generic points. -/
@[reassoc]
theorem ηC_transition {n m : ℕ} (h : n ≤ m) :
    𝒞.ηC m ≫ 𝒞.transition h = SAV.specMap (fieldInclusion f p h) ≫ 𝒞.ηC n :=
  (Standard.exists_unique_model_hom (𝒞.C m) (𝒞.C n) (𝒞.ηC m) ⟨𝒞.flat_ηC m, 𝒞.mono_ηC m⟩
    (𝒞.ηC n) ⟨𝒞.flat_ηC n, 𝒞.mono_ηC n⟩ (fieldInclusion f p h)).exists.choose_spec

/-- The transition map is the only morphism compatible with the generic points. -/
theorem eq_transition {n m : ℕ} (h : n ≤ m) (g : (𝒞.C m).toOver ⟶ (𝒞.C n).toOver)
    (hg : 𝒞.ηC m ≫ g = SAV.specMap (fieldInclusion f p h) ≫ 𝒞.ηC n) : g = 𝒞.transition h :=
  (Standard.exists_unique_model_hom (𝒞.C m) (𝒞.C n) (𝒞.ηC m) ⟨𝒞.flat_ηC m, 𝒞.mono_ηC m⟩
    (𝒞.ηC n) ⟨𝒞.flat_ηC n, 𝒞.mono_ηC n⟩ (fieldInclusion f p h)).unique hg (𝒞.ηC_transition h)

/-- The transition maps lie over `X`. -/
@[reassoc]
theorem transition_π {n m : ℕ} (h : n ≤ m) : 𝒞.transition h ≫ 𝒞.π n = 𝒞.π m := by
  refine (Standard.exists_unique_model_hom (𝒞.C m) 𝒞.X (𝒞.ηC m) ⟨𝒞.flat_ηC m, 𝒞.mono_ηC m⟩
    𝒞.ηX ⟨𝒞.flat_ηX, 𝒞.mono_ηX⟩ (IsScalarTower.toAlgHom K F (coverField f p m))).unique ?_
    (𝒞.ηC_π m)
  rw [ηC_transition_assoc, 𝒞.ηC_π n, ← Category.assoc, ← SAV.specMap_comp,
    fieldInclusion_comp_toAlgHom]

/-- The transition map from a level to itself is the identity. -/
theorem transition_refl (n : ℕ) : 𝒞.transition (le_refl n) = 𝟙 _ :=
  (𝒞.eq_transition (le_refl n) (𝟙 _) (by
    rw [Category.comp_id, fieldInclusion_refl, SAV.specMap_id, Category.id_comp])).symm

/-- The transition maps compose. -/
@[reassoc]
theorem transition_trans {n m k : ℕ} (h₁ : n ≤ m) (h₂ : m ≤ k) :
    𝒞.transition h₂ ≫ 𝒞.transition h₁ = 𝒞.transition (h₁.trans h₂) :=
  𝒞.eq_transition (h₁.trans h₂) _ (by
    rw [ηC_transition_assoc, ηC_transition, ← Category.assoc, ← SAV.specMap_comp,
      fieldInclusion_trans])

end CoverTower

end SectionConjecture

end
