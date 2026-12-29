import SectionConjecture.LogBound.PlaneAnchor.PoleVanishing

/-! # The pole divisor on the opposite axis chart

All poles lie in the chart where s₂ is invertible. There the pullback
of u = s₁/s₂ cuts out the reduced divisor of the denominator s₁.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection

open AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData CategoryTheory Polynomial

variable {K : Type} [Field K] {V : SchFT K} {P Q : V.ratPt} {n : ℕ}
  {J : JoiningSection V P Q n} [Fintype J.ι] {c d : (Fin n → J.ι) → K}
  (hX : (J.L ^ n).Generates (J.axisPair c d))
  {D : SchFT ℂ} {σ : K →+* ℂ} (a : SFT.Cart (Sp.map σ) D V)

local instance poleDivisorFintype : Fintype (J.baseChange a).ι := inferInstanceAs (Fintype J.ι)

/-- Every pole lies on the opposite chart, and vanishing at all poles
is enough for divisibility by the pullback of the axis coordinate. -/
theorem axis_pole_divisor (hv : RowSelection.Vertical (J.baseChange a) (σ ∘ c) (σ ∘ d))
    (aff : IsAffineOpen (J.axisOpen d)) :
    let W := a.hom ⁻¹ᵁ J.axisOpen d
    (∀ x : D.ratPt, x.val.eval ((J.baseChange a).planeSection (σ ∘ c)) = 0 →
      x.val.support ∈ W) ∧
    ∀ b : Γ(D.X, W), (∀ (x : D.ratPt) (hx : x.val.support ∈ W),
      x.val.eval ((J.baseChange a).planeSection (σ ∘ c)) = 0 →
      x.val.evalOs (D.X.germOs W x.val.support hx b) = 0) →
      (a.hom.app (J.axisOpen d)).hom (axisAlgebraMap (reverse_axis hX) X) ∣ b := by
  intro W
  constructor
  · intro x hx
    have h := hv.centre x hx
    erw [J.baseChange_planeSection d a] at h
    rw [x.val.eval_def, Scheme.Hom.rawMap_apply,
      ← isUnit_iff_ne_zero, isUnit_map_iff, isUnit_map_iff] at h
    exact (J.planeSection_regular d).mem_unitOpen.mpr h
  intro b hb
  obtain ⟨I, hs, hI⟩ := hv.denominator.2
  have : Smooth (D.closedSub I).π := (SFT.snc_closedSub hI none).smooth
  have : AlgebraicGeometry.IsReduced I.subscheme := Smooth.isReduced (D.closedSub I).π
  have : IsAffineHom a.hom :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) a.pb.flip (by infer_instance)
  refine vanishing_of_simple (aff.preimage a.hom) _ I ?_ b ?_
  · intro x hx
    have hx' := (J.planeSection_regular d).mem_unitOpen.mp hx
    have hu := (IsUnit.of_mul_eq_one_right _ (Scheme.mul_rinv hx')).map (a.hom.mapOs x)
    rw [hs]
    erw [J.baseChange_planeSection c a, Scheme.Hom.rawMap_apply, ← a.hom.mapOs_germOs,
      germ_axisAlgebraMap_X (reverse_axis hX) (a.hom x) hx, map_mul]
    exact (Ideal.span_singleton_mul_right_unit hu _).symm
  · intro x hx h
    apply hb x hx
    rwa [mem_support_iff_stalk_ne_top, hs, Ne, Ideal.span_singleton_eq_top,
      ← isUnit_map_iff x.val.evalOs, ← x.val.eval_def, isUnit_iff_ne_zero, not_ne_iff] at h

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
