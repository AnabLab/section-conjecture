import SectionConjecture.Standard.DivisionTranslation
import SectionConjecture.Standard.AbelianQuotient
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Saturation of the component through the origin

For §2 (intnorms.tex, l.13–15), quotient the Albanese variety by the fiber of the pointed
component over the base point. The quotient map factors through multiplication by `N`,
so this fiber contains the full kernel of multiplication.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace SectionConjecture.Standard

open AbelianVariety.Hom

section

variable {k : Type} [Field k] {A B : AbelianVariety k} {X U : Over (Spec (.of k))}
  {x₀ : 𝟙_ (Over (Spec (.of k))) ⟶ X} {a : X ⟶ A.toOver}

/-- The quotient homomorphism factors through multiplication by `N` once the quotient of
the division map on a pointed cover is constant on its kernel pair. -/
theorem exists_mulBy_fac_of_isAlbanese (ha : AbelianVariety.IsAlbanese x₀ a)
    (N : ℕ) (p : U ⟶ X) [Flat p.left] [QuasiCompact p.left] [Surjective p.left]
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ U) (hx : x ≫ p = x₀)
    (u : U ⟶ A.toOver) (hu : x ≫ u = η[A.toOver])
    (hdiv : p ≫ a = u ≫ toOverHom (AbelianVariety.mulBy A N))
    (q : A ⟶ B) (hq : ∀ {V : Over (Spec (.of k))} (y z : V ⟶ U),
      y ≫ p = z ≫ p → y ≫ u ≫ toOverHom q = z ≫ u ≫ toOverHom q) :
    ∃ g : A ⟶ B, q = AbelianVariety.mulBy A N ≫ g := by
  let f := u ≫ toOverHom q
  have hp := (IsPullback.of_hasPullback p p).map (Over.forget _)
  obtain ⟨b, hb⟩ := IsRegularEpi.exists_of_isKernelPair p.left hp f.left
    (congrArg Over.Hom.left (hq _ _ pullback.condition))
  let b' : X ⟶ B.toOver := Over.homMk b (by
    rw [← cancel_epi p.left, ← Category.assoc, hb, Over.w, Over.w])
  have hb' : p ≫ b' = f := Over.OverMorphism.ext hb
  have hb₀ : x₀ ≫ b' = η[B.toOver] := by
    rw [← hx, Category.assoc, hb']
    exact AbelianVariety.comp_toOverHom_eq_one hu q
  obtain ⟨g, hg, -⟩ := ha.existsUnique_fac B b' hb₀
  refine ⟨g, ha.hom_ext ?_⟩
  have hf : u ≫ toOverHom q = u ≫ toOverHom (AbelianVariety.mulBy A N) ≫ toOverHom g := by
    rw [← Category.assoc, ← hdiv, Category.assoc, hg]
    exact hb'.symm
  have hpu : p ≫ a ≫ toOverHom q = p ≫ a ≫ toOverHom (AbelianVariety.mulBy A N ≫ g) := by
    rw [← Category.assoc, ← Category.assoc p, hdiv, Category.assoc, Category.assoc,
      ← toOverHom_comp, ← toOverHom_comp, AbelianVariety.mulBy_comp, AbelianVariety.mulBy_comp]
    simp only [toOverHom_comp]
    rw [← Category.assoc, hf]
    simp only [Category.assoc]
  exact Over.OverMorphism.ext ((cancel_epi p.left).mp (congrArg Over.Hom.left hpu))

end

variable {k : Type} [Field k] {C U X : Over (Spec (.of k))} {A : AbelianVariety k}
  {a : X ⟶ A.toOver} {N : ℕ} {x₀ : 𝟙_ (Over (Spec (.of k))) ⟶ X}

/-- Every point of the division cover over a point in the pointed component belongs to
the same component. The assertion holds over every test scheme. -/
theorem exists_lift_division_of_isAlbanese (ha : AbelianVariety.IsAlbanese x₀ a)
    {c : C ⟶ X} {d : C ⟶ A.toOver}
    (hc : IsPullback c d a (toOverHom (AbelianVariety.mulBy A N)))
    (e : U ⟶ C) [IsOpenImmersion e.left] (he : IsClosed (Set.range e.left))
    [GeometricallyConnected U.hom]
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ U) (hx : x ≫ e ≫ c = x₀) (hu : x ≫ e ≫ d = 1)
    [IsFinite (e ≫ c).left] [Etale (e ≫ c).left] [Surjective (e ≫ c).left]
    [IsFinite (pullback x₀ (e ≫ c)).hom] [Etale (pullback x₀ (e ≫ c)).hom]
    [Mono (pullback.snd x₀ (e ≫ c) ≫ e ≫ d)]
    (hi : IsClosedImmersion (pullback.snd x₀ (e ≫ c) ≫ e ≫ d).left)
    {V : Over (Spec (.of k))} (y : V ⟶ U) (w : V ⟶ C) (hw : y ≫ e ≫ c = w ≫ c) :
    ∃ z : V ⟶ U, z ≫ e = w := by
  let p := e ≫ c
  let u := e ≫ d
  let H := pullback x₀ p
  let j : H ⟶ A.toOver := pullback.snd x₀ p ≫ u
  obtain ⟨hone, hinv, hmul, hd⟩ :=
    pointedFiber_subgroup_of_shift x₀ A p u x hx hu
      (fun r s v hrs ↦ exists_shift_of_geometricallyConnected hc e he r s v hrs)
  obtain ⟨B, q, -, -, -, -, hker, -⟩ :=
    exists_abelianVariety_quotient A j hi hone hinv hmul
  have hq {T : Over (Spec (.of k))} (r s : T ⟶ U) (hrs : r ≫ p = s ≫ p) :
      r ≫ u ≫ toOverHom q = s ≫ u ≫ toOverHom q := by
    obtain ⟨b, hb⟩ := hd r s hrs
    have hh := (hker T (b ≫ j)).mpr ⟨b, rfl, fun v hv ↦ (cancel_mono j).mp hv⟩
    have eq : (r ≫ u) * (b ≫ j) = s ≫ u := by rw [hb, mul_inv_cancel_left]
    have := congrArg (fun v ↦ v ≫ toOverHom q) eq
    simpa only [MonObj.mul_comp, hh, mul_one, Category.assoc] using this
  have hdiv : p ≫ a = u ≫ toOverHom (AbelianVariety.mulBy A N) := by
    simp only [p, u, Category.assoc, hc.w]
  obtain ⟨g, hg⟩ := exists_mulBy_fac_of_isAlbanese ha N p x hx u hu hdiv q hq
  let t := (y ≫ u)⁻¹ * (w ≫ d)
  have ht : t ≫ toOverHom (AbelianVariety.mulBy A N) = 1 := by
    have h : (y ≫ u) ≫ toOverHom (AbelianVariety.mulBy A N) =
        (w ≫ d) ≫ toOverHom (AbelianVariety.mulBy A N) := by
      rw [Category.assoc, ← hdiv, ← Category.assoc, hw, Category.assoc, hc.w, Category.assoc]
    have h' : (y ≫ u) * t = w ≫ d := mul_inv_cancel_left _ _
    conv_rhs at h => lhs; rw [← h']
    rw [MonObj.mul_comp] at h
    exact (mul_left_cancel (a := (y ≫ u) ≫ toOverHom (AbelianVariety.mulBy A N))
      (h.symm.trans (mul_one _).symm))
  have htq : t ≫ toOverHom q = 1 := by
    rw [hg, toOverHom_comp, ← Category.assoc, ht, MonObj.one_comp]
  obtain ⟨b, hb, -⟩ := (hker V t).mp htq
  let l := b ≫ pullback.snd x₀ p
  have hl : (toUnit V ≫ x) ≫ p = l ≫ p := by
    rw [Category.assoc, hx, show l = b ≫ pullback.snd x₀ p from rfl, Category.assoc,
      ← pullback.condition, ← Category.assoc, toUnit_unique (b ≫ pullback.fst x₀ p)]
  obtain ⟨z, hz, hz'⟩ :=
    exists_shift_of_geometricallyConnected hc e he (toUnit V ≫ x) l y hl
  refine ⟨z, hc.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hz, hw]
  · have hlu : l ≫ u = t := (Category.assoc _ _ _).trans hb
    change z ≫ e ≫ d = _ at hz'
    rw [Category.assoc, hz', Category.assoc, hu, MonObj.comp_one, inv_one, one_mul, hlu]
    exact mul_inv_cancel_left _ _

end SectionConjecture.Standard
