import OAI.AlgebraicGeometry.Divisors.LineBundles.ValuationExtensionOf
import OAI.NumberTheory.ShaAV.Statement.Points
import SectionConjecture.Foundations.AbVarProduct

/-! # Extension of fixed points over Dedekind domains (draft Theorem 7.5) -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open OAI.AlgebraicGeometry.Divisors.LineBundles.ValuationExtensionOf.BundleCycles.ValuationExtension
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Normalization.Scheme

namespace SectionConjecture.PartI

private theorem valuationRing_stalk (R : Type) [CommRing R] [IsDedekindDomain R]
    (x : Spec (.of R)) : ValuationRing ((Spec (.of R)).presheaf.stalk x) := by
  let S := (Spec (.of R)).presheaf.stalk x
  let p : PrimeSpectrum R := x
  let : Algebra R S := (StructureSheaf.toStalk R p).hom.toAlgebra
  have : IsLocalization.AtPrime S p.asIdeal := StructureSheaf.IsLocalization.to_stalk R p
  change ValuationRing S
  by_cases hp : p.asIdeal = ⊥
  · have : IsFractionRing R S := by
      convert! (inferInstance : IsLocalization.AtPrime S p.asIdeal)
      delta IsFractionRing IsLocalization.AtPrime
      apply Eq.to_iff
      congr 1
      ext y
      change y ∈ nonZeroDivisors R ↔ y ∉ p.asIdeal
      rw [hp, Ideal.mem_bot, mem_nonZeroDivisors_iff_ne_zero]
    let : Field S := IsFractionRing.toField R
    infer_instance
  · have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hp S
    infer_instance

private theorem genericMap_eq_comp (R : CommRingCat.{0}) [IsDomain R]
    (L : Type) [Field L] [Algebra R L] [IsFractionRing R L] :
    ∃ u : Spec (Spec R).functionField ⟶ Spec (.of L), IsIso u ∧
      u ≫ Spec.map (CommRingCat.ofHom (algebraMap R L)) = genericMap (Spec R) := by
  let e := IsLocalization.algEquiv (nonZeroDivisors R) L (Spec R).functionField
  refine ⟨Spec.map e.toRingEquiv.toCommRingCatIso.hom, inferInstance, ?_⟩
  rw [← Spec.map_comp, genericMap, Spec.fromSpecStalk_eq]
  congr 1
  ext r
  exact e.commutes r

/-- A point of an abelian variety over the fraction field of a Dedekind domain
extends over that domain (the valuative step of Theorem 7.5). -/
theorem exists_point_of_dedekind {k R L : Type} [Field k] [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra k R] [Algebra R L] [Algebra k L] [IsScalarTower k R L] [IsFractionRing R L]
    (A : SAV.AbVar k) (x : A.Point L) :
    ∃ y : A.Point R, A.map (IsScalarTower.toAlgHom k R L) y = x := by
  obtain ⟨u, _, hu⟩ := genericMap_eq_comp (.of R) L
  let f := SAV.specMap (IsScalarTower.toAlgHom k R L)
  change u ≫ f.left = _ at hu
  let a := Additive.toMul x
  have ha : (u ≫ a.left) ≫ A.sch.hom = genericMap (Spec (.of R)) ≫ (SAV.spec k R).hom := by
    rw [Category.assoc, Over.w, ← hu, Category.assoc, Over.w]
  have : A.sch.left.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from A.sch.hom]; infer_instance⟩
  obtain ⟨y, hy, hy'⟩ := exists_extension (X := Spec (.of R)) (SAV.spec k R).hom A.sch.hom
    (u ≫ a.left) ha (valuationRing_stalk R)
  refine ⟨Additive.ofMul (Over.homMk y hy'), congrArg Additive.ofMul ?_⟩
  apply Over.OverMorphism.ext
  change f.left ≫ y = a.left
  apply (cancel_epi u).mp
  rw [← Category.assoc, hu, hy]

/-- Descend a point to a fraction field when every fixed scalar can be expressed
as a quotient of chart coordinates (draft Theorem 7.5, lines 231–232). -/
theorem exists_integral_point_of_fixed {k R L : Type} [Field k] [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra k R] [Algebra k L] (A : SAV.AbVar k) (i : R →ₐ[k] L)
    (hi : Function.Injective i) {ι : Type} (s : ι → L →ₐ[k] L)
    (hs : ∀ z, (∀ t, s t z = z) → ∃ a b : R, b ≠ 0 ∧ z * i b = i a)
    (g : A.Point L) (hg : ∀ t, A.map (s t) g = g) :
    ∃ y : A.Point R, A.map i y = g := by
  let e : FractionRing R →ₐ[k] L := IsFractionRing.liftAlgHom hi
  have he (r : R) : e (algebraMap R (FractionRing R) r) = i r :=
    IsFractionRing.lift_algebraMap (g := i.toRingHom) hi r
  have hr (z : L) (hz : ∀ t, s t z = z) : z ∈ Set.range e := by
    obtain ⟨a, b, hb, hab⟩ := hs z hz
    refine ⟨algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b, ?_⟩
    rw [map_div₀, he, he, div_eq_iff ((map_ne_zero_iff i hi).mpr hb), hab]
  obtain ⟨x, hx⟩ := SAV.spec_descent_of_fixed (X := A.sch) e s hr (Additive.toMul g)
    (fun t => congrArg Additive.toMul (hg t))
  let x' : A.Point (FractionRing R) := Additive.ofMul x
  have hx' : A.map e x' = g := congrArg Additive.ofMul hx
  obtain ⟨y, hy⟩ := exists_point_of_dedekind (R := R) A x'
  have hei : e.comp (IsScalarTower.toAlgHom k R (FractionRing R)) = i := AlgHom.ext he
  refine ⟨y, ?_⟩
  rw [← hei, A.map_comp, hy, hx']


end SectionConjecture.PartI
