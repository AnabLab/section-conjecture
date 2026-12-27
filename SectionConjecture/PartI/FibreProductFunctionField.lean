import SectionConjecture.Standard.CurveCoverGenericFibre

/-!
# The function field of a fibre product of curves

Let `g : Y → X` and `d : D → X` be surjective morphisms of smooth projective curves over a field
`L` whose fibre product `Z = D ×_X Y` is again a smooth projective curve, and let `F_X`, `F_Y`,
`F_D`, `F` be the function fields. Then `F = F_D ⊗_{F_X} F_Y`
(`algebra_isPushout`), so `F_Y / F_X` is finite, `F_Y` generates `F` over `F_D`, and
`[F : F_D] = [F_Y : F_X]` (`finrank_eq`).

Proof: `g` is finite (`isFinite_of_surjective`), so its generic fibre is `Spec F_Y`, and the
generic fibre of the finite morphism `Z → D` is `Spec F`
(`Standard.isPullback_generic_of_isFinite`). By transitivity of fibre products,
`Spec F = Spec F_D ×_D Z = Spec F_D ×_X Y = Spec F_D ×_{Spec F_X} Spec F_Y`.

This is used for the curves `D_{χ,n} = D_χ ×_X Y_n` of `splitlocal.tex` l.106–113
(`SplitPieces.finrank_eq_of_isPullback`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace SectionConjecture.SplitPieces.FibreProductFunctionField

variable {L : Type} [Field L]

/-- A surjective morphism of smooth projective curves is finite. -/
theorem isFinite_of_surjective {Y X : SmoothProjCurve L} (g : Y.toOver ⟶ X.toOver)
    [Surjective g.left] : IsFinite g.left := by
  have : IsIntegral Y.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton Y.toOver.hom
  have : IsProper (g.left ≫ X.toOver.hom) := by
    rw [Over.w g]
    infer_instance
  have : IsProper g.left := IsProper.of_comp g.left X.toOver.hom
  have : IsLocallyNoetherian Y.toOver.left :=
    LocallyOfFiniteType.isLocallyNoetherian Y.toOver.hom
  have : CompactSpace Y.toOver.left := QuasiCompact.compactSpace_of_compactSpace Y.toOver.hom
  have : IsNoetherian Y.toOver.left := ⟨⟩
  have : Nontrivial X.toOver.left := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have := topologicalKrullDim_zero_of_discreteTopology X.toOver.left
    rw [X.dim_eq_one] at this
    exact absurd this (by decide)
  exact OAI.PiExponent.CurveMorphismFinite.isFinite_of_proper_dominant g.left Y.dim_eq_one.le

section

variable {X Y D Z : SmoothProjCurve L} {g : Y.toOver ⟶ X.toOver} {d : D.toOver ⟶ X.toOver}
  {a : Z.toOver ⟶ Y.toOver} {b : Z.toOver ⟶ D.toOver}
  {FX FY FD F : Type} [Field FX] [Field FY] [Field FD] [Field F]
  [Algebra L FX] [Algebra L FY] [Algebra L FD] [Algebra L F]
  [Algebra FX FY] [Algebra FX FD] [Algebra FY F] [Algebra FD F]
  [IsScalarTower L FX FY] [IsScalarTower L FX FD] [IsScalarTower L FY F] [IsScalarTower L FD F]
  {ηX : SAV.spec L FX ⟶ X.toOver} {ηY : SAV.spec L FY ⟶ Y.toOver}
  {ηD : SAV.spec L FD ⟶ D.toOver} {ηZ : SAV.spec L F ⟶ Z.toOver}

/-- **`Spec F = Spec F_D ×_{Spec F_X} Spec F_Y`** for the function fields of a fibre product
`Z = D ×_X Y` of curves, with `Y → X` surjective. -/
theorem isPullback_spec (h : IsPullback a.left b.left g.left d.left) [Surjective g.left]
    (hηX : Flat ηX.left ∧ Mono ηX.left) (hηY : Flat ηY.left ∧ Mono ηY.left)
    (hηD : Flat ηD.left ∧ Mono ηD.left) (hηZ : Flat ηZ.left ∧ Mono ηZ.left)
    (hg : ηY ≫ g = SAV.specMap (IsScalarTower.toAlgHom L FX FY) ≫ ηX)
    (hd : ηD ≫ d = SAV.specMap (IsScalarTower.toAlgHom L FX FD) ≫ ηX)
    (ha : ηZ ≫ a = SAV.specMap (IsScalarTower.toAlgHom L FY F) ≫ ηY)
    (hb : ηZ ≫ b = SAV.specMap (IsScalarTower.toAlgHom L FD F) ≫ ηD) :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap FY F)))
      (Spec.map (CommRingCat.ofHom (algebraMap FD F)))
      (Spec.map (CommRingCat.ofHom (algebraMap FX FY)))
      (Spec.map (CommRingCat.ofHom (algebraMap FX FD))) := by
  have : IsFinite g.left := isFinite_of_surjective g
  have : IsFinite b.left := MorphismProperty.of_isPullback h ‹IsFinite g.left›
  have hY := Standard.isPullback_generic_of_isFinite X Y ηX hηX ηY hηY g hg
  have hZ := Standard.isPullback_generic_of_isFinite D Z ηD hηD ηZ hηZ b hb
  -- `Spec F = Spec F_D ×_X Y`
  have hZX := hZ.paste_horiz h
  have ha' : ηZ.left ≫ a.left = Spec.map (CommRingCat.ofHom (algebraMap FY F)) ≫ ηY.left :=
    congr($(ha).left)
  have hd' : ηD.left ≫ d.left = Spec.map (CommRingCat.ofHom (algebraMap FX FD)) ≫ ηX.left :=
    congr($(hd).left)
  rw [ha', hd'] at hZX
  have := hηX.2
  refine IsPullback.of_right hZX ?_ hY
  rw [← cancel_mono ηX.left, Category.assoc, Category.assoc, ← hY.w, ← hd', ← Category.assoc,
    ← ha', Category.assoc, h.w, ← Category.assoc, hZ.w, Category.assoc]

/-- **`F = F_D ⊗_{F_X} F_Y`** for the function fields of a fibre product `Z = D ×_X Y` of curves,
with `Y → X` surjective. -/
theorem algebra_isPushout (h : IsPullback a.left b.left g.left d.left)
    [Surjective g.left]
    (hηX : Flat ηX.left ∧ Mono ηX.left) (hηY : Flat ηY.left ∧ Mono ηY.left)
    (hηD : Flat ηD.left ∧ Mono ηD.left) (hηZ : Flat ηZ.left ∧ Mono ηZ.left)
    (hg : ηY ≫ g = SAV.specMap (IsScalarTower.toAlgHom L FX FY) ≫ ηX)
    (hd : ηD ≫ d = SAV.specMap (IsScalarTower.toAlgHom L FX FD) ≫ ηX)
    (ha : ηZ ≫ a = SAV.specMap (IsScalarTower.toAlgHom L FY F) ≫ ηY)
    (hb : ηZ ≫ b = SAV.specMap (IsScalarTower.toAlgHom L FD F) ≫ ηD)
    [Algebra FX F] [IsScalarTower FX FY F] [IsScalarTower FX FD F] :
    Algebra.IsPushout FX FD FY F := by
  have hP := isPullback_spec h hηX hηY hηD hηZ hg hd ha hb
  rw [← CommRingCat.isPushout_iff_isPushout]
  have hw : CommRingCat.ofHom (algebraMap FX FY) ≫ CommRingCat.ofHom (algebraMap FY F) =
      CommRingCat.ofHom (algebraMap FX FD) ≫ CommRingCat.ofHom (algebraMap FD F) :=
    Spec.map_injective (by rw [Spec.map_comp, Spec.map_comp, hP.w])
  have hop : IsPushout (CommRingCat.ofHom (algebraMap FX FD)).op.unop
      (CommRingCat.ofHom (algebraMap FX FY)).op.unop
      (CommRingCat.ofHom (algebraMap FD F)).op.unop
      (CommRingCat.ofHom (algebraMap FY F)).op.unop :=
    (IsPullback.of_map Scheme.Spec (congrArg Quiver.Hom.op hw) hP).unop
  exact hop

/-- **The function fields of a fibre product of curves.** Let `Z = D ×_X Y` be a fibre product of
smooth projective curves over `L` which is itself such a curve, with `Y → X` surjective, and let
`F_X`, `F_Y`, `F_D`, `F` be the function fields, with the maps given by the morphisms. Then
`F_Y / F_X` is finite, `F_Y` generates `F` over `F_D`, and `[F : F_D] = [F_Y : F_X]`. -/
theorem finrank_eq (h : IsPullback a.left b.left g.left d.left)
    [Surjective g.left]
    (hηX : Flat ηX.left ∧ Mono ηX.left) (hηY : Flat ηY.left ∧ Mono ηY.left)
    (hηD : Flat ηD.left ∧ Mono ηD.left) (hηZ : Flat ηZ.left ∧ Mono ηZ.left)
    (hg : ηY ≫ g = SAV.specMap (IsScalarTower.toAlgHom L FX FY) ≫ ηX)
    (hd : ηD ≫ d = SAV.specMap (IsScalarTower.toAlgHom L FX FD) ≫ ηX)
    (ha : ηZ ≫ a = SAV.specMap (IsScalarTower.toAlgHom L FY F) ≫ ηY)
    (hb : ηZ ≫ b = SAV.specMap (IsScalarTower.toAlgHom L FD F) ≫ ηD) :
    FiniteDimensional FX FY ∧ IntermediateField.adjoin FD (Set.range (algebraMap FY F)) = ⊤ ∧
      Module.finrank FD F = Module.finrank FX FY := by
  have hP := isPullback_spec h hηX hηY hηD hηZ hg hd ha hb
  let : Algebra FX F := ((algebraMap FY F).comp (algebraMap FX FY)).toAlgebra
  have : IsScalarTower FX FY F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower FX FD F := IsScalarTower.of_algebraMap_eq' <| by
    have hw := hP.w
    rw [← Spec.map_comp, ← Spec.map_comp] at hw
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hw)
  have hpush := algebra_isPushout h hηX hηY hηD hηZ hg hd ha hb
  have hbc : IsBaseChange FD (IsScalarTower.toAlgHom FX FY F).toLinearMap := hpush.out
  refine ⟨?_, ?_, ?_⟩
  · have : IsFinite g.left := isFinite_of_surjective g
    have hf : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap FX FY))) :=
      MorphismProperty.of_isPullback
        (Standard.isPullback_generic_of_isFinite X Y ηX hηX ηY hηY g hg) this
    rw [IsFinite.SpecMap_iff] at hf
    exact RingHom.finite_algebraMap.mp hf
  · refine eq_top_iff.mpr fun x hx ↦ ?_
    clear hx
    induction x using hbc.inductionOn with
    | tmul y => exact IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩
    | smul c y hy => exact IntermediateField.smul_mem _ hy
    | add y z hy hz => exact add_mem hy hz
  · rw [← hbc.equiv.finrank_eq, Module.finrank_baseChange]

end

end SectionConjecture.SplitPieces.FibreProductFunctionField
