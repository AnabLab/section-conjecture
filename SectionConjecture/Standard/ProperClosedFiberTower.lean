import SectionConjecture.Standard.CoverSpecialization.FieldExtension

/-!
# Descent of finite étale covers of a proper scheme's closed fibre

Approximate the closed fibre by closed fibres of proper schemes over Noetherian local
rings, then descend a given finite étale cover to one of these fibres.
-/

namespace SectionConjecture.Standard.CoverSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence.Spread

/-- The map `b` on closed fibres is induced by a map from `X` to a proper scheme `Z` over
a local ring essentially of finite type over ℤ. The map to `Z` need not exhibit `X` as a
base change. -/
def IsClosedFiberStage {A : Type} [CommRing A] [IsLocalRing A] {X X₀ Z₀ : Scheme.{0}}
    (f : X ⟶ Spec (.of A)) (i : X₀ ⟶ X) (f₀ : X₀ ⟶ Spec (.of (IsLocalRing.ResidueField A)))
    (b : X₀ ⟶ Z₀) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R)
    (_ : Algebra.EssFiniteType ℤ R) (φ : R →+* A) (_ : IsLocalHom φ)
    (Z : Scheme.{0}) (p : Z ⟶ Spec (.of R)) (_ : IsProper p) (iR : Z₀ ⟶ Z)
    (p₀ : Z₀ ⟶ Spec (.of (IsLocalRing.ResidueField R))) (a : X ⟶ Z),
    IsPullback iR p₀ p (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) ∧
    a ≫ p = f ≫ Spec.map (CommRingCat.ofHom φ) ∧ b ≫ iR = i ≫ a ∧
    b ≫ p₀ = f₀ ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.map φ))

/-- **Standard result.** The closed fibre of a proper scheme over a local ring is a limit
of closed fibres of proper schemes over local rings essentially of finite type over ℤ
(needs further decomposition).

By the Stacks Project, Lemma 32.13.3 (Tag 0A0P), approximate `f` by proper morphisms of
finite type ℤ-schemes with affine transitions. Localize each base at the image of the
closed point and base change the corresponding proper scheme. The local rings and their
residue fields have colimits `A` and its residue field, respectively. Taking closed fibres
preserves affine transitions and commutes with the limit. This is the final general-case
argument of Lemma 58.9.1 (Tag 0A48), used in manuscript §5, `splitglobal.tex` lines 103–108.

Searched this project, Mathlib, openai/math and TauCeti. Applying `sft_descends` with
`Spreads` for properness requires finite presentation, which properness over an arbitrary
local ring need not imply. -/
theorem exists_closedFiber_tower {A : Type} [CommRing A] [IsLocalRing A] {X X₀ : Scheme.{0}}
    (f : X ⟶ Spec (.of A)) [IsProper f] (i : X₀ ⟶ X)
    (f₀ : X₀ ⟶ Spec (.of (IsLocalRing.ResidueField A)))
    (h : IsPullback i f₀ f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))) :
    ∃ (I : Type) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirectedOrder I)
      (S : Tower (WithTop I)) (_ : S.Good) (e : X₀ ≅ S.obj ⊤), ∀ j : I,
      IsClosedFiberStage f i f₀ (e.hom ≫ S.map (le_top (a := (j : WithTop I)))) := by
  sorry

/-- A finite étale cover of the closed fibre descends to the closed fibre of a proper
stage (Stacks Project, Tag 0A48, manuscript §5, `splitglobal.tex` lines 103–108). -/
theorem exists_closedFiber_stage {A : Type} [CommRing A] [IsLocalRing A] {X X₀ Y₀ : Scheme.{0}}
    (f : X ⟶ Spec (.of A)) [IsProper f] (i : X₀ ⟶ X)
    (f₀ : X₀ ⟶ Spec (.of (IsLocalRing.ResidueField A)))
    (h : IsPullback i f₀ f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))))
    (q₀ : Y₀ ⟶ X₀) [IsFinite q₀] [Etale q₀] :
    ∃ (Z₀ : Scheme.{0}) (b : X₀ ⟶ Z₀), IsClosedFiberStage f i f₀ b ∧ Extends b q₀ := by
  obtain ⟨I, _, _, _, S, _, e, hS⟩ := exists_closedFiber_tower f i f₀ h
  obtain ⟨j, Y, q, hfin, het, l, hl⟩ := exists_finiteEtale_stage S (q₀ ≫ e.hom)
  refine ⟨S.obj j, e.hom ≫ S.map le_top, hS j, Y, q, hfin, het, l, ?_⟩
  exact .of_iso hl (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

end SectionConjecture.Standard.CoverSpecialization
