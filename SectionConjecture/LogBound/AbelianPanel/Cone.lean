import SectionConjecture.LogBound.AbelianPanel
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.RingTheory.OrzechProperty

/-!
# A basis adapted to the cone of two sections

The left column comes from the boundary map, with the sign of `Cell.coneLES`.
Each other column lifts the given absolute cohomology vector.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Module

namespace SectionConjecture.LogBound.AbelianPanel

section Algebra

variable {R L M N ι : Type} [CommRing R] [AddCommGroup L] [AddCommGroup M]
  [AddCommGroup N] [Module R L] [Module R M] [Module R N]

/-- Extend the prescribed outer bases across a short exact sequence. -/
lemma adapted_basis (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hf : Function.Injective f)
    (h : Function.Exact f g) (hg : Function.Surjective g)
    (b : Basis Unit R L) (d : Basis ι R N) :
    ∃ c : Basis (Unit ⊕ ι) R M, c (.inl ()) = f (b ()) ∧ ∀ i, g (c (.inr i)) = d i := by
  have := Module.Projective.of_basis d
  obtain ⟨l, hl⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg)
  obtain ⟨e, he, he'⟩ := h.splitSurjectiveEquiv hf ⟨l, hl⟩
  refine ⟨(b.prod d).map e.symm, ?_, fun i => ?_⟩
  · rw [Basis.map_apply, he, LinearMap.comp_apply]
    exact congrArg e.symm (Prod.ext (Basis.prod_apply_inl_fst ..) (Basis.prod_apply_inl_snd ..))
  · rw [Basis.map_apply, he', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact Basis.prod_apply_inr_snd b d i

/-- Two sections have the same retraction in rank one. -/
private lemma unique_retraction (b : Basis Unit R L) (d : Basis Unit R M)
    (f : L →ₗ[R] M) (g : M →ₗ[R] L) (hg : Function.LeftInverse g f) :
    Function.Surjective f := by
  have := Module.Finite.of_basis b
  let e := d.equiv b (Equiv.refl Unit)
  have hi := OrzechProperty.injective_of_surjective_of_injective e.toLinearMap g
    e.injective hg.surjective
  exact fun v => ⟨g v, hi (hg (g v))⟩

end Algebra

variable {H : Hall} {B : SchFT H.A} (s₀ s₁ : SFT.base (Sp H.A) ⟶ B)

/-- The formal difference whose cone defines the two-section cell. -/
abbrev difference : single (SFT.base (Sp H.A)) ⟶ single B :=
  singleZ (FreeAbelianGroup.of s₁ - FreeAbelianGroup.of s₀)

section Coefficients

variable (R : Type) [CommRing R] (P : (SchFT H.A)ᵒᵖ ⥤ Cx.{0}) [Cx.ScalarF R P]

/-- The boundary column, with its scalar action. -/
def delta : ((single (SFT.base (Sp H.A))).coh P).H 0 →ₗ[R] ((pointsCell s₀ s₁).coh P).H 1 where
  toFun := coneδ P (difference s₀ s₁) (show (0 : ℤ) + 1 = 1 from rfl)
  map_add' := map_add (coneδ P (difference s₀ s₁) (show (0 : ℤ) + 1 = 1 from rfl))
  map_smul' := (coneδ_smul P R (difference s₀ s₁) (show (0 : ℤ) + 1 = 1 from rfl))

private lemma pull_difference_zero
    (b : Basis Unit R (((single (SFT.base (Sp H.A))).coh P).H 0))
    (d : Basis Unit R (((single B).coh P).H 0)) (v : ((single B).coh P).H 0) :
    (pull P (difference s₀ s₁)).H 0 v = 0 := by
  let f := (pull P (singleMap B.toBase)).HLinear (pull_linear P R _) 0
  let g (s : SFT.base (Sp H.A) ⟶ B) :=
    (pull P (singleMap s)).HLinear (pull_linear P R _) 0
  have retraction (s : SFT.base (Sp H.A) ⟶ B) : Function.LeftInverse (g s) f := by
    intro x
    dsimp only [f, g, Cx.Hom.HLinear_apply]
    rw [← AddMonoidHom.comp_apply, ← Cx.comp_H, ← pull_comp, ← singleMap_comp,
      show s ≫ B.toBase = 𝟙 _ from Subsingleton.elim .., singleMap_id, pull_id, Cx.id_H]
    rfl
  obtain ⟨x, rfl⟩ := unique_retraction b d f (g s₀) (retraction s₀) v
  rw [difference, singleZ_sub, singleZ_of, singleZ_of, pull_sub, Cx.sub_H,
    AddMonoidHom.sub_apply, sub_eq_zero]
  exact (retraction s₁ x).trans (retraction s₀ x).symm

/-- Restriction from the cone to the target of the defining arrow. -/
def cut : ((pointsCell s₀ s₁).coh P).H 1 →ₗ[R] ((single B).coh P).H 1 :=
  (pull P (inCone (difference s₀ s₁))).HLinear (pull_linear _ _ _) 1

/-- Short exactness for any scalar cohomology theory with these ranks. -/
lemma exact_coeff
    (b : Basis Unit R (((single (SFT.base (Sp H.A))).coh P).H 0))
    (d : Basis Unit R (((single B).coh P).H 0))
    (h : Subsingleton (((single (SFT.base (Sp H.A))).coh P).H 1)) :
    Function.Injective (delta s₀ s₁ R P) ∧
    Function.Exact (delta s₀ s₁ R P) (cut s₀ s₁ R P) ∧
    Function.Surjective (cut s₀ s₁ R P) := by
  have les := coneLES P (difference s₀ s₁)
  refine ⟨?_, les.left (show (0 : ℤ) + 1 = 1 from rfl), Cx.surj_of_exact_zero (les.mid 1) h⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨v, rfl⟩ := (les.right (show (0 : ℤ) + 1 = 1 from rfl) x).mp hx
  exact pull_difference_zero s₀ s₁ R P b d v

end Coefficients

/-- The boundary column in the de Rham frame. -/
abbrev boundary := delta s₀ s₁ H.A (Geo.N H.A)

/-- Restrict a relative class to the absolute cohomology of the ambient scheme. -/
abbrev restrictN : (pointsCell s₀ s₁).HN 1 →ₗ[H.A] (single B).HN 1 :=
  cut s₀ s₁ H.A (Geo.N H.A)

/-- The cone sequence in degree one is short exact. -/
theorem cone_exact (b : Basis Unit H.A ((single (SFT.base (Sp H.A))).HN 0))
    (d : Basis Unit H.A ((single B).HN 0))
    (h : Subsingleton ((single (SFT.base (Sp H.A))).HN 1)) :
    Function.Injective (boundary s₀ s₁) ∧ Function.Exact (boundary s₀ s₁) (restrictN s₀ s₁) ∧
      Function.Surjective (restrictN s₀ s₁) :=
  exact_coeff s₀ s₁ H.A (Geo.N H.A) b d h

/-- An adapted basis with prescribed boundary class and prescribed images of
the remaining columns in the absolute cohomology. -/
theorem cone_basis {ι : Type} (b : Basis Unit H.A ((single (SFT.base (Sp H.A))).HN 0))
    (d : Basis Unit H.A ((single B).HN 0))
    (h : Subsingleton ((single (SFT.base (Sp H.A))).HN 1)) (a : Basis ι H.A ((single B).HN 1)) :
    ∃ c : Basis (Unit ⊕ ι) H.A ((pointsCell s₀ s₁).HN 1),
      c (.inl ()) = boundary s₀ s₁ (b ()) ∧ ∀ i, restrictN s₀ s₁ (c (.inr i)) = a i := by
  obtain ⟨inj, ex, surj⟩ := cone_exact s₀ s₁ b d h
  exact adapted_basis _ _ inj ex surj b a

end SectionConjecture.LogBound.AbelianPanel
