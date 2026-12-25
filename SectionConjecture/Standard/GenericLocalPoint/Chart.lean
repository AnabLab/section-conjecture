import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import SectionConjecture.Standard.CurveModel

/-! Passage from smooth affine charts of a curve to embeddings of its function field. -/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory

private noncomputable def algHomOfSpecMap {K R T : Type} [Field K] [CommRing R] [CommRing T]
    [Algebra K R] [Algebra K T] (f : Spec (.of T) ⟶ Spec (.of R))
    (hf : f ≫ (SAV.spec K R).hom = (SAV.spec K T).hom) : R →ₐ[K] T where
  toRingHom := (Spec.preimage f).hom
  commutes' k := by
    have he : CommRingCat.ofHom (algebraMap K R) ≫ Spec.preimage f =
        CommRingCat.ofHom (algebraMap K T) := by
      apply Spec.map_injective
      change f ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) =
        Spec.map (CommRingCat.ofHom (algebraMap K T)) at hf
      simpa only [Spec.map_comp, Spec.map_preimage] using hf
    exact congrArg (fun g : CommRingCat.of K ⟶ CommRingCat.of T ↦ g k) he

/-- An injective point of a smooth affine curve chart extends to a map from the function field,
using the identification of the generic point with the given flat monomorphism. -/
theorem nonempty_algHom_of_smooth_chart {K L F : Type} [Field K] [NumberField K]
    [Field L] [Algebra K L] [Field F] [Algebra K F] (C : SmoothProjCurve K)
    (ηC : SAV.spec K L ⟶ C.toOver) (hflat : Flat ηC.left) (hmono : Mono ηC.left)
    (z : SAV.spec K F ⟶ C.toOver)
    (h : ∀ (S : Type) [CommRing S] [Algebra K S] [IsDomain S]
      [Algebra.IsStandardSmoothOfRelativeDimension 1 K S] [Algebra.FiniteType K S]
      [Ring.DimensionLEOne S], (S →ₐ[K] F) → ∃ j : S →ₐ[K] F, Function.Injective j) :
    Nonempty (L →ₐ[K] F) := by
  let X := C.toOver.left
  let π := C.toOver.hom
  let x : X := z.left (IsLocalRing.closedPoint F)
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have : SmoothOfRelativeDimension 1 π :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, fun y ↦ by
      exact_mod_cast (π.rdim_eq_dim y).trans C.dim_eq_one⟩
  -- Choose a standard smooth affine chart containing the center of the local point.
  obtain ⟨U, _, V, hV, hx, e, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := π) x
  have hU : U = ⊤ := le_antisymm le_top fun y _ ↦ by
    rw [Subsingleton.elim y (π x)]
    exact e hx
  subst U
  let S := Γ(X, V)
  let a : CommRingCat.of K ⟶ S := (Scheme.ΓSpecIso (.of K)).inv ≫ π.appLE ⊤ V le_top
  let : Algebra K S := a.hom.toAlgebra
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have : IsDomain S := inferInstanceAs (IsDomain Γ(X, V))
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 K S := by
    apply (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mp
    exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _
      (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv hs
  have : Algebra.IsStandardSmooth K S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (n := 1)
  have : Algebra.FiniteType K S := inferInstance
  have dimS : ringKrullDim S ≤ 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← C.dim_eq_one]
    exact hV.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le
  have : Ring.KrullDimLE 1 S := Ring.krullDimLE_iff.mpr (by simpa using dimS)
  have : Ring.DimensionLEOne S := ⟨fun ne hprime ↦ hprime.isMaximal_of_ne_bot ne⟩
  have ha : hV.fromSpec ≫ π = (SAV.spec K S).hom := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec π (isAffineOpen_top _) hV le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  have hzRange : Set.range z.left ⊆ Set.range hV.fromSpec := by
    have : Subsingleton (SAV.spec K F).left := inferInstanceAs (Subsingleton (PrimeSpectrum F))
    rintro y ⟨t, rfl⟩
    rw [hV.range_fromSpec, Subsingleton.elim t (IsLocalRing.closedPoint F)]
    exact hx
  let zV := IsOpenImmersion.lift hV.fromSpec z.left hzRange
  have hzV : zV ≫ (SAV.spec K S).hom = (SAV.spec K F).hom := by
    rw [← ha, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w]
  obtain ⟨j, hj⟩ := h S (algHomOfSpecMap zV hzV)
  -- Extend the injective chart point along the localization at the generic point.
  let : Algebra K X.functionField := Algebra.compHom X.functionField (algebraMap K S)
  have : IsScalarTower K S X.functionField := IsScalarTower.of_algebraMap_eq' rfl
  have : IsFractionRing S X.functionField := functionField_isFractionRing_of_isAffineOpen X V hV
  let j' : X.functionField →ₐ[K] F := IsFractionRing.liftAlgHom hj
  have hg : Spec.map (X.germToFunctionField V) ≫ hV.fromSpec =
      X.fromSpecStalk (genericPoint X) := hV.fromSpecStalk_eq_fromSpecStalk _
  have hπ : X.fromSpecStalk (genericPoint X) ≫ π = (SAV.spec K X.functionField).hom := by
    rw [← hg, Category.assoc, ha]
    change Spec.map (X.germToFunctionField V) ≫ Spec.map a =
      Spec.map (CommRingCat.ofHom (algebraMap K X.functionField))
    rw [← Spec.map_comp]
    rfl
  obtain ⟨i, hi⟩ := (Scheme.Hom.flat_mono_iff_generic ηC.left).mp ⟨hflat, hmono⟩
  have hiK : i.inv ≫ (SAV.spec K L).hom = (SAV.spec K X.functionField).hom := by
    rw [← Over.w ηC, ← hi]
    simpa [Category.assoc, X, π] using hπ
  exact ⟨j'.comp (algHomOfSpecMap i.inv hiK)⟩

end SectionConjecture.Standard
