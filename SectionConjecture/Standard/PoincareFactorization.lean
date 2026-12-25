import SectionConjecture.PartI.KummerSeparationAux
import SectionConjecture.PartI.SpecialFibreAbel
import SectionConjecture.Standard.PoincareSection
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Factoring through the image of a homomorphism of abelian varieties, up to isogeny

Poincaré's complete reducibility theorem in the form used for the norm on the geometric special
fibres of the row covers (draft §4, `splitlocal.tex` l.151–156, for
`SplitPieces.exists_specialFibre_splitting_row`): over an algebraically closed field, a
homomorphism `f : A → C` of abelian varieties whose image lies in the image of `g : B → C`
factors through `g` up to multiplication by some `d > 0`.

Abelian varieties over `κ` are group objects in schemes over `Spec κ` which are proper, smooth
and geometrically connected, as in `AV.torsionScheme_finite_flat`; their `κ`-points are the
morphisms from the unit `𝟙_ = Spec κ`. The residue fields of interest have characteristic `p`.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped MonObj

namespace SectionConjecture.Standard

open SAV AV

/-- For the factorization in draft Lemma 4.1 (`splitlocal.tex`, lines 145–167), lift both
maps to the reduced image of `g` and split the resulting surjection up to multiplication. -/
private theorem exists_pow_comp_eq_comp_of_spec {k : Type} [Field k] [IsAlgClosed k]
    {A B C : AbVar k} (f : A.sch ⟶ C.sch) (g : B.sch ⟶ C.sch) [IsMonHom f] [IsMonHom g]
    (h : ∀ x : spec k k ⟶ A.sch, ∃ y : spec k k ⟶ B.sch, x ≫ f = y ≫ g) :
    ∃ (u : A.sch ⟶ B.sch) (d : ℕ), IsMonHom u ∧ 0 < d ∧ ((𝟙 A.sch) ^ d) ≫ f = u ≫ g := by
  have hg (y : B.Point k) : Additive.toMul (homPoint g k y) = Additive.toMul y ≫ g := rfl
  obtain ⟨H, hH⟩ := image_subgroup g hg
  obtain ⟨q, hq, hsurj, hqe⟩ := lift_to_image hg H hH
  have hmem (x : A.Point k) : homPoint f k x ∈ H.points := by
    obtain ⟨y, hy⟩ := h (Additive.toMul x)
    exact (H.range_embed _).mp
      ⟨q (Additive.ofMul y), (hqe _).trans (congrArg Additive.ofMul hy.symm)⟩
  have hf : Represented (homPoint f k) := ⟨f, fun _ => rfl⟩
  obtain ⟨t, ht, hte⟩ := PartI.exists_lift_of_represented H hf hmem
  obtain ⟨d, s, hd, hs, hqs⟩ := exists_rightInverse_nsmul_of_surjective hq hsurj
  obtain ⟨u, hu⟩ := hs.comp ht
  refine ⟨u, d, IsogenyFactor.isMonHom_of_points hu, hd, ?_⟩
  have he (x : A.Point k) : (Additive.toMul x ≫ f) ^ d = (Additive.toMul x ≫ u) ≫ g := by
    rw [← hu]
    suffices d • homPoint f k x = homPoint g k ((s.comp t) x) from
      congrArg Additive.toMul this
    rw [AddMonoidHom.comp_apply, ← hqe, hqs, map_nsmul, hte]
  have : IsReduced A.sch.left := inferInstanceAs (IsReduced A.toTC.toScheme)
  apply LogBound.Vertical.ext_over (L := k)
  intro p
  rw [MonObj.pow_comp, Category.id_comp, MonObj.comp_pow, ← Category.assoc]
  exact he (Additive.ofMul p)

-- Keep the original instance for morphism types after importing the abelian variety lemmas.
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

/-- **Standard result.** Poincaré's complete reducibility theorem, in the form: over an
algebraically closed field `κ`, a homomorphism `f : A → C` of abelian varieties whose image lies
in the image of a homomorphism `g : B → C` factors through `g` up to isogeny. That is, there are
a homomorphism `u : A → B` and `d > 0` with `f ∘ [d] = g ∘ u` (written `[d] ≫ f = u ≫ g`). The
images are compared on `κ`-points, and abelian varieties are group objects over `Spec κ` which
are proper, smooth and geometrically connected.

Lift `f` to `t : A → H` and `g` to a surjection `q : B → H` onto the reduced image `H` of `g`.
On a Poincaré complement of the reduced identity component of its kernel, `q` is an isogeny.
Its quasi-inverse gives `s : H → B` with `q ∘ s = [d]` for some `d > 0`
(`exists_rightInverse_nsmul_of_surjective`). Then `u = s ∘ t` works, as can be checked on
`κ`-points since `A` is reduced and `C` is separated.

See D. Mumford, *Abelian Varieties*, §19, Theorem 1, and J. S. Milne, *Abelian Varieties*
(v2.00, 2008), Proposition 10.1 and its proof, Proposition 7.1, Remark 8.6 and Chapter II,
§2, p. 78. For annihilation of the finite group scheme kernel see P. Deligne in J. Tate
and F. Oort, *Group schemes of prime order*, Ann. Sci. Éc. Norm. Sup. 3 (1970), §1. -/
theorem exists_pow_comp_eq_comp_of_points {κ : Type} [Field κ] [IsAlgClosed κ]
    {A B C : Over (Spec (.of κ))} [GrpObj A] [IsProper A.hom] [Smooth A.hom]
    [GeometricallyConnected A.hom] [GrpObj B] [IsProper B.hom] [Smooth B.hom]
    [GeometricallyConnected B.hom] [GrpObj C] [IsProper C.hom] [Smooth C.hom]
    [GeometricallyConnected C.hom] (f : A ⟶ C) (g : B ⟶ C) [IsMonHom f] [IsMonHom g]
    (h : ∀ x : 𝟙_ (Over (Spec (.of κ))) ⟶ A, ∃ y : 𝟙_ (Over (Spec (.of κ))) ⟶ B,
      x ≫ f = y ≫ g) :
    ∃ (u : A ⟶ B) (d : ℕ), IsMonHom u ∧ 0 < d ∧ ((𝟙 A) ^ d) ≫ f = u ≫ g := by
  have e : spec κ κ = 𝟙_ (Over (Spec (.of κ))) := congrArg Over.mk (spec_self κ)
  rw [← e] at h
  exact exists_pow_comp_eq_comp_of_spec
    (A := { sch := A, integral := LocalCover.geometricallyIntegral_of_smooth_connected A.hom })
    (B := { sch := B, integral := LocalCover.geometricallyIntegral_of_smooth_connected B.hom })
    (C := { sch := C, integral := LocalCover.geometricallyIntegral_of_smooth_connected C.hom })
    f g h

end SectionConjecture.Standard
