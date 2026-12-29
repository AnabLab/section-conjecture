/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.JoiningSection
import OAI.NumberTheory.Transcendence.Geo.Proj.Renders
import OAI.NumberTheory.Transcendence.Geo.Proj.Relative
import OAI.NumberTheory.Transcendence.Geo.Proj.ZeroIdeal

/-! # The plane morphism with fixed joining coordinate

A choice of the second coordinate nonvanishing at the geometric zeros of
the first produces a finite morphism for every third coordinate. The
pullback of the first coordinate line is the prescribed joining divisor.
-/

noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory Limits AlgebraicGeometry

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection

variable {K : Type} [Field K] {C : SchFT K} {P Q : C.ratPt} {n : ℕ}
  (J : JoiningSection C P Q n) [Fintype J.ι]
  (c d : (Fin n → J.ι) → K)

/-- Evaluation of an ordered monomial coefficient vector on the curve. -/
abbrev planeSection : C.X.Raw :=
  C.π.linCombo c (fun j => ∏ i, J.s (j i))

/-- The joining section comes first. -/
def planeTriple : Fin 3 → C.X.Raw :=
  ![J.coord, J.planeSection c, J.planeSection d]

theorem planeSection_regular : (J.L ^ n).Reg (J.planeSection c) := by
  have hr (j : Fin n → J.ι) : (J.L ^ n).Reg (∏ i, J.s (j i)) := by
    simpa using LineBundle.reg_prod (I := Finset.univ) (N := fun _ : Fin n => J.L)
      (f := fun i => J.s (j i)) (fun i _ => J.gen.reg _)
  exact C.π.reg_sum_spCoord hr c

theorem planeTriple_regular (i : Fin 3) : (J.L ^ n).Reg (J.planeTriple c d i) := by
  fin_cases i
  · exact J.regular
  · exact J.planeSection_regular c
  · exact J.planeSection_regular d

section GeometricTest

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (σ : K →+* Ω)

/-- Only one geometric fibre needs to be tested for common zeros. -/
theorem unit_cover
    (hc : ∀ x : C.pt (Sp.pt σ), x.val.eval J.coord = 0 →
      x.val.eval (J.planeSection c) ≠ 0) (z : C.X) :
    IsUnit (J.coord z) ∨ IsUnit (J.planeSection c z) := by
  let U := C.X.unitOpen J.coord ⊔ C.X.unitOpen (J.planeSection c)
  have hu (y : C.X) : y ∈ U ↔ IsUnit (J.coord y) ∨ IsUnit (J.planeSection c y) :=
    or_congr J.regular.mem_unitOpen (J.planeSection_regular c).mem_unitOpen
  by_contra hz
  obtain ⟨x, hx⟩ := C.π.exists_geom_of_locallyClosed (Sp.pt σ)
    (U := (U : Set C.X)ᶜ) ⟨z, fun h => hz ((hu z).mp h)⟩ U.isOpen.isClosed_compl.isLocallyClosed
  apply hx
  apply (hu _).mpr
  rw [← isUnit_map_iff x.val.evalOs, ← x.val.eval_def,
    ← isUnit_map_iff x.val.evalOs (J.planeSection c x.val.support), ← x.val.eval_def,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  exact or_iff_not_imp_left.mpr fun h => hc x (not_ne_iff.mp h)

theorem plane_generates
    (hc : ∀ x : C.pt (Sp.pt σ), x.val.eval J.coord = 0 →
      x.val.eval (J.planeSection c) ≠ 0) :
    (J.L ^ n).Generates (J.planeTriple c d) := by
  refine ⟨J.planeTriple_regular c d, fun z => ?_⟩
  rcases J.unit_cover c σ hc z with h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩

end GeometricTest

variable {J c d}

/-- The relative projective morphism associated to the generated triple. -/
def planeMap (h : (J.L ^ n).Generates (J.planeTriple c d)) :
    C ⟶ PSpace.rel (Fin 3) (Sp K) :=
  PSpace.relLift C h.hom

theorem planeMap_finite [IsProjective C.π] (h : (J.L ^ n).Generates (J.planeTriple c d))
    (hn : 0 < n) : IsFinite (planeMap h).hom := by
  have := IsProjective.isProper C.π
  have := QuasiCompact.compactSpace_of_compactSpace C.π
  exact h.isFinite C.π (J.veryAmple_pow hn).isAmple

theorem plane_finite (J : JoiningSection C P Q n) [Fintype J.ι]
    (c d : (Fin n → J.ι) → K) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (σ : K →+* Ω)
    [IsProjective C.π] (hn : 0 < n)
    (hc : ∀ x : C.pt (Sp.pt σ), x.val.eval J.coord = 0 →
      x.val.eval (J.planeSection c) ≠ 0) :
    IsFinite (prod.lift C.π (J.plane_generates c d σ hc).hom) :=
  planeMap_finite (J.plane_generates c d σ hc) hn

theorem planeMap_rep (h : (J.L ^ n).Generates (J.planeTriple c d))
    {F : Type} [Field F] {s : (Sp K).pt F} (x : C.pt s) :
    PSpace.Rep (PSpace.relPt ((planeMap h).pt x))
      ![x.val.eval J.coord, x.val.eval (J.planeSection c), x.val.eval (J.planeSection d)] := by
  rw [planeMap, PSpace.relPt_relLift]
  have he : (fun i => x.val.eval (J.planeTriple c d i)) =
      ![x.val.eval J.coord, x.val.eval (J.planeSection c), x.val.eval (J.planeSection d)] := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact h.hasCoords.rep x.val

/-- The coordinate line with equation `X₀ = 0` in the relative plane. -/
def joiningLine (K : Type) [Field K] : (Sp K ⨯ PSpace (Fin 3)).IdealSheafData :=
  PSpace.zeroIdeal (fun _ : Unit => MvPolynomial.X (0 : Fin 3))
    (fun _ => ⟨1, MvPolynomial.isHomogeneous_X ..⟩)

/-- Equality of ideal sheaves, including the scheme structure along the line. -/
theorem joiningLine_comap (h : (J.L ^ n).Generates (J.planeTriple c d)) :
    (joiningLine K).comap (planeMap h).hom = J.I := by
  apply Scheme.IdealSheafData.ext_stalk
  intro z
  change ((joiningLine K).comap (prod.lift C.π h.hom)).stalk z = _
  rw [J.stalk, joiningLine, PSpace.stalk_comap_zeroIdeal]
  simp only [PSpace.poly_X, PSpace.prod_lift_rawMap_relX, Set.range_const]
  have he : J.coord = h.hasCoords.unit.val * h.hom.rawMap (PSpace.X 0) :=
    (h.hasCoords.unit_mul 0).symm
  change _ = Ideal.span {J.coord z}
  rw [he, Pi.mul_apply, Ideal.span_singleton_mul_left_unit
    (Pi.isUnit_iff.mp h.hasCoords.unit.isUnit z)]

/-- Restriction of the plane morphism to the joining divisor. -/
def onJoiningLine (h : (J.L ^ n).Generates (J.planeTriple c d)) :
    J.divisor ⟶ (PSpace.rel (Fin 3) (Sp K)).closedSub (joiningLine K) :=
  (planeMap h).closedSub _ _ (joiningLine_comap h).le

theorem joiningLine_pullback (h : (J.L ^ n).Generates (J.planeTriple c d)) :
    IsPullback (onJoiningLine h).hom (C.closedImm J.I).hom
      ((PSpace.rel (Fin 3) (Sp K)).closedImm (joiningLine K)).hom (planeMap h).hom :=
  (planeMap h).isPullback_closedSub_of_eq (joiningLine_comap h).symm

theorem preimage_joining_chart (h : (J.L ^ n).Generates (J.planeTriple c d)) :
    (planeMap h).hom ⁻¹ᵁ PSpace.relChart (Sp K) (0 : Fin 3) = J.I.support.compl := by
  change prod.lift C.π h.hom ⁻¹ᵁ PSpace.relChart (Sp K) (0 : Fin 3) = _
  rw [h.preimage_relChart]
  change C.X.unitOpen J.coord = _
  apply SetLike.ext
  intro z
  change z ∈ C.X.unitOpen J.coord ↔ z ∉ J.I.support
  rw [J.regular.mem_unitOpen, Scheme.IdealSheafData.mem_support_iff_stalk_ne_top,
    not_ne_iff, J.stalk, Ideal.span_singleton_eq_top]

section ChangeField

variable (J c d) {F : Type} [Field F] {f : K →+* F} {C' : SchFT F}
  (a : SFT.Cart (Sp.map f) C' C)

local instance : Fintype (J.baseChange a).ι := inferInstanceAs (Fintype J.ι)

theorem baseChange_planeSection :
    (J.baseChange a).planeSection (f ∘ c) = a.hom.rawMap (J.planeSection c) := by
  unfold planeSection
  rw [Scheme.Hom.rawMap_linCombo _ _ _ a.hom C'.π f a.over]
  simp only [map_prod]
  rfl

theorem baseChange_planeTriple :
    (J.baseChange a).planeTriple (f ∘ c) (f ∘ d) =
      fun i => a.hom.rawMap (J.planeTriple c d i) := by
  funext i
  fin_cases i
  · exact J.baseChange_coord a
  · exact J.baseChange_planeSection c a
  · exact J.baseChange_planeSection d a

theorem baseChange_plane_generates (h : (J.L ^ n).Generates (J.planeTriple c d)) :
    ((J.baseChange a).L ^ n).Generates ((J.baseChange a).planeTriple (f ∘ c) (f ∘ d)) := by
  rw [J.baseChange_planeTriple c d a]
  change (a.hom.lineMap J.L ^ n).Generates _
  rw [← map_pow]
  exact h.pull a.hom

theorem baseChange_planeMap (h : (J.L ^ n).Generates (J.planeTriple c d)) :
    a.Comm (PSpace.relCart (Fin 3) (Sp.map f))
      (planeMap (J.baseChange_plane_generates c d a h)) (planeMap h) := by
  rw [PSpace.relCart_comm_iff, planeMap, planeMap, PSpace.relLift_snd, PSpace.relLift_snd]
  apply PSpace.HasCoords.unique (J.baseChange_plane_generates c d a h).hasCoords
  rw [J.baseChange_planeTriple c d a]
  exact h.hasCoords.comp a.hom

theorem joiningLine_baseChange (f : K →+* F) :
    joiningLine F = (joiningLine K).comap (PSpace.relCart (Fin 3) (Sp.map f)).hom := by
  unfold joiningLine
  exact PSpace.zeroIdeal_map _ _ f _ _ (fun _ => MvPolynomial.map_X ..)

theorem baseChange_onJoiningLine (h : (J.L ^ n).Generates (J.planeTriple c d)) :
    (J.divisorCart a).Comm
      ((PSpace.relCart (Fin 3) (Sp.map f)).closedSub _ _ (joiningLine_baseChange f))
      (onJoiningLine (J.baseChange_plane_generates c d a h)) (onJoiningLine h) :=
  (J.baseChange_planeMap c d a h).closedSub rfl (joiningLine_baseChange f) _ _

end ChangeField

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
