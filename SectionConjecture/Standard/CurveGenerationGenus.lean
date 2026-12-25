import OAI.AlgebraicGeometry.NumericalDimension.CurveProjection
import SectionConjecture.AbelianVarieties.ClosedDimension
import SectionConjecture.AbelianVarieties.Cosets
import SectionConjecture.AbelianVarieties.Subvariety.Image
import SectionConjecture.Foundations.LogHom
import SectionConjecture.Standard.CurveModel
import SectionConjecture.Standard.PointedCurveGenus
import SectionConjecture.Curves.Places

/-!
# A curve that generates an abelian variety has genus at least its dimension

For draft Lemma 7.1 (`lem:separate`, layerfinite.tex l.33–35): the image curve of the two Abel
maps generates the Jacobian, so its normalization has genus at least `g`.
-/

open SAV

namespace SectionConjecture.Standard

open AV AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry.AbelianVariety.Hom (toOverHom)
open scoped CategoryTheory.MonObj

/-- **Standard result.** Let `C` be a smooth projective curve over an algebraically closed field
`k`, with function field `K'`, and `f : C → A` a morphism to an abelian variety whose image
generates `A`: it lies in no translate `x + B` of an abelian subvariety `B` of smaller dimension.
Then `dim A ≤ g(C)`. Here `f` is given by its generic point `P ∈ A(K')`, which determines it (a
rational map from a smooth curve to a proper variety extends), and `f(C) ⊆ x + B` means that the
point `P - x` lies in `B`.

For draft Lemma 7.1 (`lem:separate`), choose `c₀ ∈ C(k)` and factor `f - f(c₀)` through
the pointed Albanese map `C → J` by a homomorphism `ψ : J → A` (J. S. Milne, *Jacobian
varieties*, in *Arithmetic Geometry*, Cornell–Silverman eds., Springer, 1986, Proposition 6.1).
The closed image of `ψ` contains `P - f(c₀)`, so generation gives `dim A ≤ dim ψ(J) ≤ dim J`.
In arbitrary characteristic, `exists_isAlbanese_dim_le_genus` bounds `dim J` by `g(C)`
using the injection of the tangent space of the abelian part of `Pic⁰` into `H¹(C, 𝒪_C)`. -/
theorem dim_le_genus_of_generates {k K' : Type} [Field k] [IsAlgClosed k] [Field K']
    [Algebra k K'] (hK' : IsCurveFunctionField k K') {A : AbVar k} (P : A.Point K')
    (hP : ∀ (B : Subvariety A) (x : A.Point k),
      image (P - A.map (Algebra.ofId k K') x) ∈ B.carrier → A.dim ≤ B.dim) :
    A.dim ≤ genus k K' := by
  obtain ⟨X, ξ, hξ⟩ := hK'.exists_smoothProjCurve_of_perfectField
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  -- Extend the given point from the generic point of the smooth model.
  obtain ⟨f, hf⟩ : ∃ f : X.toOver ⟶ A.sch, ξ ≫ f = P.toMul := by
    have : SmoothOfRelativeDimension 1 X.toOver.hom :=
      Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨X.smooth, fun z ↦ by
        exact_mod_cast (X.toOver.hom.rdim_eq_dim z).trans X.dim_eq_one⟩
    obtain ⟨i, hi⟩ := (Scheme.Hom.flat_mono_iff_generic ξ.left).mp hξ
    have hg : (i.inv ≫ P.toMul.left) ≫ A.sch.hom =
        X.toOver.left.fromSpecStalk (genericPoint _) ≫ X.toOver.hom := by
      rw [← cancel_epi i.hom, Category.assoc i.inv, Iso.hom_inv_id_assoc,
        ← Category.assoc, hi, Over.w, Over.w]
    obtain ⟨g, hg, hgo⟩ :=
      OAI.NumericalDimensionOne.exists_extension_from_functionField_of_smooth_curve
        X.toOver.hom A.sch.hom _ hg
    refine ⟨Over.homMk g hgo, Over.OverMorphism.ext ?_⟩
    change ξ.left ≫ g = P.toMul.left
    rw [← hi, Category.assoc, hg, Iso.hom_inv_id_assoc]
  -- Translate by the value at a rational point to apply the Albanese property.
  have : CompactSpace X.toOver.left := QuasiCompact.compactSpace_of_compactSpace X.toOver.hom
  obtain ⟨z, -, hz⟩ := (isClosed_univ (X := X.toOver.left)).exists_closed_singleton
    Set.univ_nonempty
  let c₀ : 𝟙_ (Over (Spec (.of k))) ⟶ X.toOver :=
    Over.homMk (pointOfClosedPoint X.toOver.hom z hz) (pointOfClosedPoint_comp ..)
  let x : A.Point k := Additive.ofMul (toUnit (spec k k) ≫ c₀ ≫ f)
  let f₀ := f / (toUnit X.toOver ≫ c₀ ≫ f)
  have hc₀ : c₀ ≫ f₀ = η[A.sch] := by
    unfold f₀
    rw [GrpObj.comp_div, comp_toUnit_assoc, toUnit_unit, Category.id_comp, div_self',
      MonObj.one_eq_one]
  have hval : ξ ≫ f₀ = Additive.toMul (P - A.map (Algebra.ofId k K') x) := by
    change ξ ≫ (f / (toUnit X.toOver ≫ c₀ ≫ f)) = P.toMul /
      (specMap (Algebra.ofId k K') ≫ toUnit (spec k k) ≫ c₀ ≫ f)
    rw [GrpObj.comp_div, hf, comp_toUnit_assoc, comp_toUnit_assoc]
  obtain ⟨J, a, ha, hJ⟩ := exists_isAlbanese_dim_le_genus hK' X ξ hξ c₀
  obtain ⟨ψ, hψ, -⟩ := ha.existsUnique_fac A.toTC f₀ hc₀
  let g : (ofTC J).sch ⟶ A.sch := toOverHom ψ
  have : IsMonHom g := inferInstanceAs (IsMonHom (toOverHom ψ))
  obtain ⟨B, hB⟩ := image_subgroup (f := homPoint g k) g (fun _ ↦ rfl)
  refine (hP B x ?_).trans ?_
  · have hfac : a ≫ g = f₀ := hψ
    unfold image
    rw [hB, ← hval, ← hfac]
    exact ⟨(ξ ≫ a).left (default : PrimeSpectrum K'), rfl⟩
  · have : IsProper (g.left ≫ A.sch.hom) := by rw [Over.w]; infer_instance
    have : IsProper g.left := IsProper.of_comp g.left A.sch.hom
    rw [Subvariety.dim, hB]
    exact topologicalKrullDim_range g.left.continuous g.left.isClosedMap hJ

end SectionConjecture.Standard
