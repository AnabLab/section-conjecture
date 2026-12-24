import SectionConjecture.PartI.MetroLocal

/-!
# Inertia on finite étale covers of proper models

The valuative criterion extends a point of the cover over the valuation ring.
Inertia fixes its reduction, so étale rigidity shows that it fixes the original point
whenever it fixes its image in the model.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory

/-- The valuative step in draft §5 (`splitglobal.tex` l.103–108), cf. SGA 1, Exp. V,
Cor. 2.4. If an inertia element fixes an `L`-point of `X` whose image in `Spec R` extends
over `w`, it fixes every lift to a finite étale cover of `X`. Here `X` is proper over
`Spec R` and we use only properness and étaleness of the cover. -/
theorem inertia_fixes_of_finite_etale {F L : Type} [Field F] [Field L] [Algebra F L]
    (w : ValuationSubring L) (τ : w.decompositionSubgroup F)
    (hτ : τ ∈ ValuationSubring.inertiaSubgroup F w)
    {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (π : X ⟶ Spec (.of R)) [IsProper π] (q : Y ⟶ X) [IsProper q] [Etale q]
    (y : Spec (.of L) ⟶ Y) (b : R →+* w)
    (hbase : y ≫ q ≫ π = Spec.map (CommRingCat.ofHom (algebraMap w L)) ≫
      Spec.map (CommRingCat.ofHom b))
    (hfix : Spec.map (CommRingCat.ofHom (τ : Gal(L/F)).toRingEquiv.toRingHom) ≫ y ≫ q =
      y ≫ q) :
    Spec.map (CommRingCat.ofHom (τ : Gal(L/F)).toRingEquiv.toRingHom) ≫ y = y := by
  let σ := Spec.map (CommRingCat.ofHom (τ : Gal(L/F)).toRingEquiv.toRingHom)
  let t := Spec.map (CommRingCat.ofHom
    (MulSemiringAction.toRingHom (w.decompositionSubgroup F) w τ))
  let i := Spec.map (CommRingCat.ofHom (algebraMap w L))
  let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue w))
  -- The action on the valuation ring restricts to σ generically and to the identity at s.
  have hi : i ≫ t = σ ≫ i := by
    dsimp only [i, t, σ]
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have hs : s ≫ t = s := by
    dsimp only [s, t]
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    change IsLocalRing.residue w (τ • x) = IsLocalRing.residue w x
    rw [IsLocalRing.ResidueField.residue_smul]
    exact DFunLike.congr_fun (MonoidHom.mem_ker.mp hτ) (IsLocalRing.residue w x)
  -- Extend y to the valuation ring by properness of the composite.
  have hex : ValuativeCriterion.Existence (q ≫ π) :=
    (UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed (q ≫ π))).1
  obtain ⟨⟨u, hu, -⟩⟩ := (hex
    { R := w
      K := L
      i₁ := y
      i₂ := Spec.map (CommRingCat.ofHom b)
      commSq := ⟨hbase⟩ }).exists_lift
  change i ≫ u = y at hu
  have ht : i ≫ t ≫ u = σ ≫ y := by
    rw [← Category.assoc, hi, Category.assoc, hu]
  -- X is separated since the base is affine, so agreement on the generic point suffices.
  have : X.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from π]
    infer_instance⟩
  have : IsDominant i := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap w L)).mpr ?_⟩
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap w L)).mp (IsFractionRing.injective w L)]
    exact bot_le
  have hx : (t ≫ u) ≫ q = u ≫ q := by
    apply ext_of_isDominant i
    rw [← Category.assoc, ht, ← Category.assoc i, hu, Category.assoc]
    exact hfix
  have heq : t ≫ u = u := eq_of_etale_of_connected q _ _ hx s (by
    rw [← Category.assoc, hs])
  change σ ≫ y = y
  rw [← ht, heq, hu]

end SectionConjecture.Standard
