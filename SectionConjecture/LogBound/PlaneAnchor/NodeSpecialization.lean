import SectionConjecture.LogBound.PlaneAnchor.NodeDivisor
import SectionConjecture.LogBound.PlaneAnchor.AxisRatios

/-! # The equation above the selected abscissa after base change

Work in the original finite chart algebra and pull it to the complex fibre.
The scalar subtracted from the abscissa is introduced only after base change.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes

open AlgebraicGeometry Polynomial

variable {K : Type} [Field K] {V : SchFT K} {P Q : V.ratPt} {n : ℕ}
  {J : JoiningSection V P Q n} [Fintype J.ι]
  {c d : (Fin n → J.ι) → K}
  (hX : (J.L ^ n).Generates (J.axisPair c d))
  (hP : (J.L ^ n).Generates (J.planeTriple c d))
  {D : SchFT ℂ} {σ : K →+* ℂ} (a : SFT.Cart (Sp.map σ) D V)

local instance nodeSpecializationFintype : Fintype (J.baseChange a).ι := inferInstanceAs (Fintype J.ι)

/-- The exact open used in the scalar extension of the chart algebra. -/
theorem chart_iff (J : JoiningSection V P Q n) [Fintype J.ι] (c : (Fin n → J.ι) → K)
    (x : D.X) :
    x ∈ a.hom ⁻¹ᵁ J.axisOpen c ↔ x ∈ (J.baseChange a).movingChart (σ ∘ c) := by
  change a.hom x ∈ V.X.unitOpen (J.planeSection c) ↔
    x ∈ D.X.unitOpen ((J.baseChange a).planeSection (σ ∘ c))
  rw [(J.planeSection_regular c).mem_unitOpen,
    ((J.baseChange a).planeSection_regular (σ ∘ c)).mem_unitOpen]
  erw [J.baseChange_planeSection c a, Scheme.Hom.rawMap_apply, isUnit_map_iff]

theorem germ_scalar {k : Type} [Field k] (X : SchFT k) (U : X.X.Opens)
    (t : k) (x : X.X) (hx : x ∈ U) :
    X.X.germOs U x hx (X.π.appLE ⊤ U le_top (Sp.global t)) = X.π.spCoord t x := by
  rw [Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply, Sp.raw_eq_germ]
  exact (RingHom.congr_fun (Scheme.Hom.comp_germOs_appLE X.π
    (show U ≤ X.π ⁻¹ᵁ ⊤ from le_top) hx) (Sp.global t)).symm

theorem germ_axis (x : D.X) (hx : x ∈ a.hom ⁻¹ᵁ J.axisOpen c) :
    D.X.germOs _ x hx (a.hom.app _ (axisAlgebraMap hX X)) =
      (J.baseChange a).movingRatio (σ ∘ c) (σ ∘ d) x := by
  erw [← a.hom.mapOs_germOs, germ_axisAlgebraMap_X, movingRatio]
  erw [J.baseChange_planeSection d a, J.baseChange_planeSection c a,
    ← Scheme.Hom.rawMap_rinv, ← map_mul, Scheme.Hom.rawMap_apply]
  rfl

theorem germ_ordinate (x : D.X) (hx : x ∈ a.hom ⁻¹ᵁ J.axisOpen c) :
    D.X.germOs _ x hx (a.hom.app _ (axisOrdinate hP)) =
      (J.baseChange a).ordinate (σ ∘ c) x := by
  erw [← a.hom.mapOs_germOs, germ_axisOrdinate, ordinate]
  erw [J.baseChange_coord a, J.baseChange_planeSection c a,
    ← Scheme.Hom.rawMap_rinv, ← map_mul, Scheme.Hom.rawMap_apply]
  rfl

/-- The element for the vanishing test on the scalar extension B of the
affine chart. Its ideal is the one defined by the tangent test. -/
theorem cut_stalk (e : Label (J.baseChange_plane_generates c d a hP))
    {I : D.X.IdealSheafData} (H : Cut (J.baseChange_plane_generates c d a hP) e I)
    (x : D.X) (hx : x ∈ a.hom ⁻¹ᵁ J.axisOpen c) :
    let W := a.hom ⁻¹ᵁ J.axisOpen c
    let β : ℂ →+* Γ(D.X, W) := (D.π.appLE ⊤ W le_top).hom.comp Sp.global.toRingHom
    let τ := (a.hom.app (J.axisOpen c)).hom
    let r := coords (J.baseChange_plane_generates c d a hP) e 0
    I.stalk x = Ideal.span {D.X.germOs W x hx (τ (axisAlgebraMap hX X) - β r)} := by
  intro W β τ r
  rw [H.stalk _ ((chart_iff a J c x).mp hx), map_sub]
  change _ = Ideal.span {D.X.germOs _ x hx (a.hom.app _ (axisAlgebraMap hX X)) -
    D.X.germOs W x hx (D.π.appLE ⊤ W le_top (Sp.global r))}
  rw [germ_axis, germ_scalar]
  rfl

/-- Evaluation on sections of an affine open recovers the point there. -/
private theorem recover {U : V.X.Opens} (aff : IsAffineOpen U)
    (x : V.X.pt ℂ) (hx : x.support ∈ U) :
    aff.genericPt.map (x.evalOs.comp (V.X.germOs U x.support hx)) = x := by
  obtain ⟨f, hf⟩ := aff.exists_map_generic x fun t =>
    (x.specializes_support t).mem_open U.isOpen hx
  have he : x.evalOs.comp (V.X.germOs U x.support hx) = f := by
    ext t
    have h := ((aff.generic_reads t).map f).eval
    rw [hf, Scheme.pt.eval_def, V.X.rawOf_apply t hx] at h
    exact h
  rw [he, hf]

variable (e : Label (J.baseChange_plane_generates c d a hP))

theorem source_mem (x : CurveFibre (J.baseChange_plane_generates c d a hP) e) :
    (a.ratEquiv x.val).val.support ∈ J.axisOpen c := by
  rw [a.ratEquiv_val, Scheme.pt.support_pt]
  exact (chart_iff a J c _).mpr x.property.1

/-- The characters on the original algebra, before any scalar extension. -/
def character (x : CurveFibre (J.baseChange_plane_generates c d a hP) e) :
    J.axisRing c →+* ℂ :=
  (a.ratEquiv x.val).val.evalOs.comp (V.X.germOs _ _ (source_mem hP a e x))

theorem character_injective (aff : IsAffineOpen (J.axisOpen c)) :
    Function.Injective (character hP a e) := by
  intro x y he
  apply Subtype.ext
  apply a.ratEquiv.injective
  apply Subtype.ext
  exact (recover (V := V) aff _ (source_mem hP a e x)).symm.trans
    ((congrArg aff.genericPt.map he).trans (recover (V := V) aff _ (source_mem hP a e y)))

theorem character_axis (x : CurveFibre (J.baseChange_plane_generates c d a hP) e) :
    (character hP a e x).comp (axisAlgebraMap hX) =
      eval₂RingHom σ (coords (J.baseChange_plane_generates c d a hP) e 0) := by
  apply Polynomial.ringHom_ext
  · intro t
    rw [RingHom.comp_apply, axisAlgebraMap_C, character, RingHom.comp_apply,
      germ_scalar, ← Scheme.pt.eval_def, Scheme.Hom.eval_spCoord, (a.ratEquiv x.val).property,
      Sp.toRingHom_pt, coe_eval₂RingHom, eval₂_C]
  · rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, character,
      RingHom.comp_apply, germ_axisAlgebraMap_X, map_mul, ← Scheme.pt.eval_def,
      ← Scheme.pt.eval_def, Scheme.pt.eval_rinv]
    have eq := x.property.2
    rw [movingRatio_eval] at eq
    rw [J.baseChange_planeSection_eval d a, J.baseChange_planeSection_eval c a, ← div_eq_mul_inv]
    exact eq

theorem character_ordinate (x : CurveFibre (J.baseChange_plane_generates c d a hP) e) :
    character hP a e x (axisOrdinate hP) = read (J.baseChange_plane_generates c d a hP) e
      (some x) := by
  rw [character, RingHom.comp_apply, germ_axisOrdinate, map_mul, ← Scheme.pt.eval_def,
    ← Scheme.pt.eval_def, Scheme.pt.eval_rinv, ← J.baseChange_coord_eval a,
    J.baseChange_planeSection_eval c a]
  change _ = x.val.val.eval ((J.baseChange a).ordinate (σ ∘ c))
  rw [ordinate, map_mul, Scheme.pt.eval_rinv, planeSection_eval]
  rfl

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes
