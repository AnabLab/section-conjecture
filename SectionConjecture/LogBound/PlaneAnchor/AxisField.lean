/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.AxisChart
import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # A rational chart in the function field of the source

Pass from the finite free abscissa algebra to the actual function field.
A surjection of stalks at the generic point lets us test field generation
using the coordinate ring of a single affine open of the plane.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence

section Image

universe u

variable {X Y : Scheme.{u}} (g : X ⟶ Y) (U : g.image.Opens) [IsIso (g.toImage ∣_ U)]

/-- Pullback of ambient germs is surjective over the isomorphism locus. -/
theorem surjective_mapOs_of_toImage_iso (z : g.toImage ⁻¹ᵁ U) :
    Function.Surjective (g.mapOs ((g.toImage ⁻¹ᵁ U).ι z)) := by
  let W := g.toImage ⁻¹ᵁ U
  have e : W.ι ≫ g = (g.toImage ∣_ U) ≫ U.ι ≫ g.imageι := by
    rw [morphismRestrict_ι_assoc, Scheme.Hom.toImage_imageι]
  have : SurjectiveOnStalks (W.ι ≫ g) := by
    rw [e]
    infer_instance
  have hs : Function.Surjective ((W.ι ≫ g).mapOs z) :=
    (W.ι ≫ g).stalkMap_surjective z
  erw [Scheme.Hom.comp_mapOs] at hs
  intro b
  obtain ⟨a, ha⟩ := hs (W.ι.mapOs z b)
  erw [RingHom.comp_apply] at ha
  exact ⟨a, (W.ι.bijective_mapOs z).injective ha⟩

/-- A nonempty open isomorphism onto the image gives surjectivity on the
generic stalk, with no integrality assumption on the image. -/
theorem surjective_mapOs_genericPoint_of_toImage_iso [IrreducibleSpace X]
    (hU : (U : Set g.image).Nonempty) :
    Function.Surjective (g.mapOs (genericPoint X)) := by
  obtain ⟨y, hy⟩ := hU
  let W := g.toImage ⁻¹ᵁ U
  let z : W := inv (g.toImage ∣_ U) (⟨y, hy⟩ : U)
  have hη : genericPoint X ∈ W :=
    (genericPoint_specializes z.val).mem_open W.isOpen z.property
  exact surjective_mapOs_of_toImage_iso g U ⟨genericPoint X, hη⟩

end Image

section Stalk

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
  {V : X.Opens} [Nonempty V] {T : Y.Opens}

/-- Express any function as a ratio of pullbacks of regular functions on
the chosen target chart. Only the map of stalks at the generic point matters. -/
theorem generic_fraction (g : X ⟶ Y) (h : V ≤ g ⁻¹ᵁ T) (hT : IsAffineOpen T)
    (sur : Function.Surjective (g.mapOs (genericPoint X))) (b : X.functionField) :
    ∃ p q : Γ(Y, T),
      IsUnit (algebraMap Γ(X, V) X.functionField ((g.appLE T V h).hom q)) ∧
      b * algebraMap Γ(X, V) X.functionField ((g.appLE T V h).hom q) =
        algebraMap Γ(X, V) X.functionField ((g.appLE T V h).hom p) := by
  let x := genericPoint X
  have hx : x ∈ V := ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr
    (by simpa using (inferInstance : Nonempty V))
  let b' : X.Os x := b
  obtain ⟨a, ha⟩ := sur b'
  let := (Y.germOs T (g x) (h hx)).toAlgebra
  let P := (hT.primeIdealOf ⟨g x, h hx⟩).asIdeal.primeCompl
  have : IsLocalization P (Y.Os (g x)) := hT.isLocalization_stalk ⟨g x, h hx⟩
  obtain ⟨⟨p, q⟩, he⟩ := IsLocalization.surj P a
  have hu := (IsLocalization.map_units (Y.Os (g x)) q).map (g.mapOs x)
  have ht := congrArg (g.mapOs x) he
  rw [map_mul] at ht
  refine ⟨p, q, ?_⟩
  change IsUnit (((X.germOs V x hx).comp (g.appLE T V h).hom) q) ∧
    b' * ((X.germOs V x hx).comp (g.appLE T V h).hom) q =
      ((X.germOs V x hx).comp (g.appLE T V h).hom) p
  rw [← g.comp_germOs_appLE h hx]
  refine ⟨hu, ?_⟩
  rw [← ha]
  exact ht

end Stalk

/-- Finite dimension and the rank equality in the tower used for the
ordinate equation. No monogenicity on the affine chart is assumed. -/
theorem rank_of_axis {R B L : Type} [CommRing R] [CommRing B] [Field L]
    [IsDomain R] [IsDomain B] [Algebra R B] [Algebra B L] [IsFractionRing B L]
    [Module.Finite R B] [Module.Free R B] [Algebra R L] [IsScalarTower R B L]
    [Algebra (FractionRing R) L] [IsScalarTower R (FractionRing R) L] :
    FiniteDimensional (FractionRing R) L ∧
      Module.finrank R B = Module.finrank (FractionRing R) L := by
  have h := IsFractionRing.finrank_eq R (FractionRing R) B L
  exact ⟨Module.finite_of_finrank_pos (h.symm ▸ Module.finrank_pos), h.symm⟩

end SectionConjecture.LogBound.PlaneAnchor
