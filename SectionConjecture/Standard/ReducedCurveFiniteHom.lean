import SectionConjecture.Standard.NormalizationCurve

/-!
# The generic point of a curve in a scheme is not constant

Let `κ` be an algebraically closed field, `L` a function field of one variable over `κ`, and
`y : Spec L → Y` a monomorphism. On an affine open `U` of `Y` containing the image of `y`, some
function has a transcendental value in `L` (`exists_transcendental_evalAt`). Otherwise all values
lie in `κ`, so `y` factors through `Spec L → Spec κ`, which is then a flat surjective monomorphism,
hence an isomorphism; but `L` is not algebraic over `κ`.

This is the input of `Normalization.isFinite_of_transcendental` in N6.3a
(`ReducedCurve.exists_isFinite_hom`).
-/

noncomputable section

namespace SectionConjecture.ReducedCurveFiniteHom

open AlgebraicGeometry CategoryTheory Limits SectionConjecture.Normalization

variable {κ L : Type} [Field κ] [Field L] [Algebra κ L]

/-- A morphism from `Spec L` into an affine open `U` is `Spec` of its value map on `Γ(Y, U)`. -/
theorem eq_specMap_evalAt_comp_fromSpec {Y : Scheme.{0}} (y : Spec (.of L) ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) (h : ⊤ ≤ y ⁻¹ᵁ U) :
    y = Spec.map (CommRingCat.ofHom (evalAt y U h)) ≫ hU.fromSpec := by
  have e := IsAffineOpen.SpecMap_appLE_fromSpec y hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e
  rw [← cancel_epi (Spec.map (Scheme.ΓSpecIso (.of L)).inv), ← e, evalAt, CommRingCat.ofHom_hom,
    Spec.map_comp, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, Iso.hom_inv_id,
    Spec.map_id, Category.id_comp]

/-- If `κ` is algebraically closed, `L` is a function field over `κ` and `y : Spec L → Y` is a
monomorphism, then on an affine open containing the image of `y` some function has a
transcendental value in `L`. -/
theorem exists_transcendental_evalAt [IsAlgClosed κ] (hL : TauCeti.IsFunctionField κ L)
    {Y : Scheme.{0}} (y : Spec (.of L) ⟶ Y) [Mono y] {U : Y.Opens} (hU : IsAffineOpen U)
    (h : ⊤ ≤ y ⁻¹ᵁ U) : ∃ t : Γ(Y, U), Transcendental κ (evalAt y U h t) := by
  by_contra! H
  have hmem (t : Γ(Y, U)) : evalAt y U h t ∈ (algebraMap κ L).range := by
    have hx : IsAlgebraic κ (evalAt y U h t) := not_not.mp (H t)
    exact minpoly.mem_range_of_degree_eq_one κ _
      (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible hx.isIntegral))
  let e : κ ≃+* (algebraMap κ L).range := RingEquiv.ofBijective (algebraMap κ L).rangeRestrict
    ⟨fun a b hab => (algebraMap κ L).injective (congrArg Subtype.val hab),
      (algebraMap κ L).rangeRestrict_surjective⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Γ(Y, U) →+* κ, (algebraMap κ L).comp φ = evalAt y U h := by
    refine ⟨e.symm.toRingHom.comp ((evalAt y U h).codRestrict _ hmem), ?_⟩
    ext t
    exact congrArg Subtype.val (e.apply_symm_apply ⟨_, hmem t⟩)
  have hfac : Spec.map (CommRingCat.ofHom (algebraMap κ L)) ≫
      (Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec) = y := by
    rw [eq_specMap_evalAt_comp_fromSpec y hU h, ← hφ, CommRingCat.ofHom_comp, Spec.map_comp,
      Category.assoc]
  have : Mono (Spec.map (CommRingCat.ofHom (algebraMap κ L))) := mono_of_mono_fac hfac
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap κ L))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap κ L))) := by
    obtain ⟨z⟩ : Nonempty (Spec (.of L)) := inferInstance
    exact ⟨fun x => ⟨z, Subsingleton.elim (α := PrimeSpectrum κ) _ x⟩⟩
  have := Flat.isIso_of_surjective_of_mono (Spec.map (CommRingCat.ofHom (algebraMap κ L)))
  have hbij := isIso_SpecMap_iff.mp this
  obtain ⟨x, hx⟩ := hL.exists_transcendental
  obtain ⟨c, rfl⟩ := hbij.2 x
  exact hx (isAlgebraic_algebraMap c)

end SectionConjecture.ReducedCurveFiniteHom
