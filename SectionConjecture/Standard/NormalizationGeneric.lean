import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.AlgebraicGeometry.NumericalDimension.NormalDivisors

/-!
# Relative normalizations with a prescribed generic fibre

General facts for N1a.2 (#1977, `Standard/NormalModelRealize.lean`), where a normal model of a curve
`X` over a discrete valuation ring `O` is the normalization of `ℙ¹_O` in `X`.

* `isPullback_toNormalization`: if `h : X → V` is integral and `g : V → P` is a smooth
  monomorphism, the restriction to `V` of the normalization of `P` in `X` is `X`.
* `isProjective_comp_of_isFinite`: a finite scheme over a projective scheme over an affine base is
  projective.
* `isIntegralClosure_integralClosure`: the integral closure in `B` is the integral closure in `F`,
  for `B ⊆ F` integrally closed in `F`.
-/

noncomputable section

namespace SectionConjecture.Normalization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

section Schemes

variable {X V P : Scheme.{0}}

/-- **The normalization of `P` in `X`, restricted to `V`, is `X`**, for `X → V` integral and
`g : V → P` a smooth monomorphism (such as an open immersion). -/
theorem isPullback_toNormalization (h : X ⟶ V) [IsIntegralHom h] (g : V ⟶ P) [Mono g] [Smooth g]
    [QuasiCompact (h ≫ g)] [QuasiSeparated (h ≫ g)] :
    IsPullback (h ≫ g).toNormalization h (h ≫ g).fromNormalization g := by
  have hX : IsPullback (𝟙 X) h (h ≫ g) g :=
    ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst) (fun s => by simp)
      (fun s => by rw [← cancel_mono g, Category.assoc, s.condition])
      fun s m hm _ => by simpa using hm⟩⟩
  let e : X ≅ pullback (h ≫ g) g := hX.isoPullback
  have he : e.hom ≫ pullback.fst _ _ = 𝟙 X := hX.isoPullback_hom_fst
  have he' : e.hom ≫ pullback.snd _ _ = h := hX.isoPullback_hom_snd
  have : IsIntegralHom (pullback.snd (h ≫ g) g) := by
    rw [← (Iso.inv_comp_eq e).mpr he'.symm]
    infer_instance
  let a : X ⟶ pullback (h ≫ g).fromNormalization g :=
    e.hom ≫ (pullback.snd (h ≫ g) g).toNormalization ≫ (h ≫ g).normalizationPullback g
  have ha1 : a ≫ pullback.fst _ _ = (h ≫ g).toNormalization := by
    simp only [a, Category.assoc, Scheme.Hom.toNormalization_normalizationPullback_fst]
    rw [← Category.assoc, he, Category.id_comp]
  have ha2 : a ≫ pullback.snd _ _ = h := by
    simp only [a, Category.assoc, Scheme.Hom.normalizationPullback_snd,
      Scheme.Hom.toNormalization_fromNormalization, he']
  exact IsPullback.of_iso_pullback ⟨by simp⟩ (asIso a) ha1 ha2

/-- **Finite over projective is projective**, over an affine base. -/
theorem isProjective_comp_of_isFinite {S : Scheme.{0}} [IsAffine S] (f : X ⟶ P) [IsFinite f]
    (g : P ⟶ S) [IsProjective g] : IsProjective (f ≫ g) := by
  obtain ⟨L, hL⟩ := IsProjective.exists_isAmple g
  have := IsProjective.isProper g
  exact (isProjective_iff_exists_isAmple (f ≫ g)).mpr ⟨inferInstance, _, hL.pull_affine f⟩

end Schemes

section Algebra

variable {A B F : Type} [CommRing A] [CommRing B] [Field F] [Algebra A B] [Algebra A F]
  [Algebra B F] [IsScalarTower A B F]

/-- If `B ⊆ F` is integrally closed in `F`, the integral closure of `A` in `B` is the integral
closure of `A` in `F`. -/
theorem isIntegralClosure_integralClosure [IsIntegrallyClosedIn B F] :
    IsIntegralClosure (integralClosure A B) A F where
  algebraMap_injective := by
    have h := (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn B F)).1
    exact h.comp Subtype.val_injective
  isIntegral_iff {x} := by
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := (isIntegrallyClosedIn_iff.mp
        (inferInstance : IsIntegrallyClosedIn B F)).2 (hx.tower_top (A := B))
      exact ⟨⟨y, (isIntegral_algHom_iff (IsScalarTower.toAlgHom A B F)
        (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn B F)).1).mp hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2.algebraMap

/-- Integrality over `A` depends only on the image of `A`. -/
theorem isIntegral_of_forall_exists {A' : Type} [CommRing A'] [Algebra A' F]
    (h : ∀ a : A, ∃ a' : A', algebraMap A' F a' = algebraMap A F a) {x : F}
    (hx : IsIntegral A x) : IsIntegral A' x := by
  obtain ⟨P, hP, hP0⟩ := hx
  have hl : P.map (algebraMap A F) ∈ Polynomial.lifts (algebraMap A' F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact h _
  obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hP.map _)
  exact ⟨Q, hQm, by rw [Polynomial.eval₂_eq_eval_map, hQ, ← Polynomial.eval₂_eq_eval_map, hP0]⟩

/-- A field finite over a field `E₁` is finite over every field `E₂` with a larger image. -/
theorem finiteDimensional_of_forall_exists {E₁ E₂ : Type} [Field E₁] [Field E₂] [Algebra E₁ F]
    [Algebra E₂ F] [FiniteDimensional E₁ F]
    (h : ∀ x : E₁, ∃ y : E₂, algebraMap E₂ F y = algebraMap E₁ F x) : FiniteDimensional E₂ F := by
  choose φ hφ using h
  have inj := (algebraMap E₂ F).injective
  let ψ : E₁ →+* E₂ :=
    { toFun := φ
      map_one' := inj (by rw [hφ, map_one, map_one])
      map_zero' := inj (by rw [hφ, map_zero, map_zero])
      map_mul' := fun x y => inj (by rw [hφ, map_mul, map_mul, hφ, hφ])
      map_add' := fun x y => inj (by rw [hφ, map_add, map_add, hφ, hφ]) }
  let _ : Algebra E₁ E₂ := ψ.toAlgebra
  have : IsScalarTower E₁ E₂ F := .of_algebraMap_eq fun x => (hφ x).symm
  exact Module.Finite.of_restrictScalars_finite E₁ E₂ F

/-- Two rings with injective maps to `F` that have the same image are isomorphic over `F`. -/
theorem exists_ringEquiv_of_range_eq {C C' : Type} [CommRing C] [CommRing C'] (i : C →+* F)
    (i' : C' →+* F) (hi : Function.Injective i) (hi' : Function.Injective i')
    (hr : Set.range i = Set.range i') : ∃ e : C ≃+* C', i'.comp e.toRingHom = i := by
  have h : i.range = i'.range := SetLike.ext' (by simpa using hr)
  let e₁ : C ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun x y hxy => hi (congrArg Subtype.val hxy), i.rangeRestrict_surjective⟩
  let e₂ : C' ≃+* i'.range := RingEquiv.ofBijective i'.rangeRestrict
    ⟨fun x y hxy => hi' (congrArg Subtype.val hxy), i'.rangeRestrict_surjective⟩
  refine ⟨(e₁.trans (RingEquiv.subringCongr h)).trans e₂.symm, RingHom.ext fun x => ?_⟩
  have := congrArg Subtype.val (e₂.apply_symm_apply (RingEquiv.subringCongr h (e₁ x)))
  exact this

end Algebra

end SectionConjecture.Normalization
