import SectionConjecture.LogBound.PlaneAnchor.PlaneRatioCharts
import SectionConjecture.LogBound.PlaneAnchor.AdjointPresentation

/-!
# The ring presentation on the plane chart

Read normalized projective points over arbitrary rings. The resulting
presentation retains the scheme structure even on singular fibres.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

variable {R : Type} [CommRing R] {d : ℕ} (c : Terms d → R) [IsNoetherianRing R]
    {A : Type} [CommRing A]

theorem patch_affine (i : Fin 3) : IsAffine (patch c i).X := by
  have h := (PSpace.isAffineOpen_relChart (Sp R) i).preimage
    (prod.lift (model c).π (model c).j)
  unfold PSpace.relChart at h
  rw [← Scheme.Hom.comp_preimage, prod.lift_snd] at h
  exact h

private theorem sections_pt (T : Scheme.{0}) [IsAffine T]
    (u : Γ(T, ⊤) →+* A) : ∃ x : T.pt A, x.evalΓ = u := by
  refine ⟨(inv T.toSpecΓ).pt (Sp.pt u), ?_⟩
  rw [← Scheme.pt.toRingHom_pt_toSpecΓ, ← Scheme.pt.pt_comp, IsIso.inv_hom_id,
    Scheme.pt.pt_id, Sp.toRingHom_pt]

private theorem ratio_base (i : Fin 3) (x : (patch c i).X.pt A) :
    x.evalΓ.comp (Sp.adj (patch c i).π) =
      ((model c).π.pt ((incl c i).hom.pt x)).toRingHom := by
  ext z
  rw [RingHom.comp_apply, Scheme.pt.evalΓ_adj]
  change (((incl c i).hom ≫ (model c).π).pt x).toRingHom z = _
  rw [Scheme.pt.pt_comp]

/-- Ring homomorphisms on the chart are determined by the base and the ratios. -/
theorem patch_ext (i : Fin 3) {f g : Γ((patch c i).X, ⊤) →+* A}
    (h : f.comp (Sp.adj (patch c i).π) = g.comp (Sp.adj (patch c i).π))
    (e : ∀ j, f (ratio c i j) = g (ratio c i j)) : f = g := by
  let := patch_affine c i
  obtain ⟨x, rfl⟩ := sections_pt _ f
  obtain ⟨y, rfl⟩ := sections_pt _ g
  apply congrArg Scheme.pt.evalΓ
  apply (incl c i).hom.pt_injective
  apply (model c).pt_ext
  · rw [ratio_base, ratio_base] at h
    exact Sp.ptEquiv.injective h
  · apply (inChart_patch c x).ext (inChart_patch c y)
    intro j
    exact (eval_ratio_norm c x j).symm.trans ((e j).trans (eval_ratio_norm c y j))

/-- Every normalized solution defines a point and thus a map on sections. -/
theorem patch_point (i : Fin 3) (ψ : R →+* A) (v : Fin 3 → A) (hi : v i = 1)
    (h : eval₂Hom ψ v (form c) = 0) :
    ∃ u : Γ((patch c i).X, ⊤) →+* A,
      u.comp (Sp.adj (patch c i).π) = ψ ∧ ∀ j, u (ratio c i j) = v j := by
  have hv : IsUnit (v i) := hi.symm ▸ isUnit_one
  obtain ⟨p, hp⟩ := (PSpace.unimod_of_isUnit hv).exists_pt
  have hit : p ∈ (model c).image (Sp.pt ψ) := by
    apply (point_iff c _ hp).mpr
    rw [Sp.toRingHom_pt]
    exact h
  obtain ⟨y, hy, hy'⟩ := (model c).mem_image_iff.mp hit
  have inC : PSpace.InChart p i := hp.inChart_iff.mpr hv
  have inY : ⊤ ≤ y.hom ⁻¹ᵁ chartOpen c i := by
    rw [← hy'] at inC
    exact inC
  let x : (patch c i).X.pt A := ⟨(chartOpen c i).liftHom y.hom inY⟩
  have ex : (incl c i).hom.pt x = y := Scheme.pt.ext ((chartOpen c i).liftHom_ι y.hom inY)
  refine ⟨x.evalΓ, ?_, fun j => ?_⟩
  · rw [ratio_base, ex, hy, Sp.toRingHom_pt]
  · refine (eval_ratio_norm c x j).trans ?_
    rw [ex, hy']
    simpa only [hi, one_mul] using hp.mul_normVec inC j

/-- The homogeneous equation dehomogenized on Z = 1. -/
def affineEquation : MvPolynomial (Fin 2) R :=
  eval₂Hom C ![X 1, 1, X 0] (form c)

omit [IsNoetherianRing R] in
theorem chart_eval (ψ : R →+* A) (v : Fin 2 → A) :
    eval₂Hom ψ v (affineEquation c) = eval₂Hom ψ ![v 1, 1, v 0] (form c) := by
  have h : (eval₂Hom ψ v).comp (eval₂Hom C ![X 1, 1, X 0]) =
      eval₂Hom ψ ![v 1, 1, v 0] := by
    ext j
    · simp
    · fin_cases j <;> simp
  exact DFunLike.congr_fun h _

/-- The exact presentation on the integration chart. -/
theorem patch_presentation :
    let f := eval₂Hom (Sp.adj (patch c 1).π) ![ratio c 1 2, ratio c 1 0]
    Function.Surjective f ∧ RingHom.ker f = Ideal.span {affineEquation c} := by
  apply Adjoint.chart_presentation
  · rw [chart_eval]
    have eq : (![ratio c 1 0, 1, ratio c 1 2] : Fin 3 → _) = ratio c 1 := by
      funext j
      fin_cases j <;> simp [ratio_self]
    change eval₂Hom _ ![ratio c 1 0, 1, ratio c 1 2] _ = _
    rw [eq]
    exact patch_equation c 1
  · intro B _ ψ w hw
    rw [chart_eval] at hw
    obtain ⟨u, h, e⟩ := patch_point c 1 ψ ![w 1, 1, w 0] rfl hw
    have ew : u ∘ ![ratio c 1 2, ratio c 1 0] = w := by
      funext j
      fin_cases j
      · exact e 2
      · exact e 0
    refine ⟨u, ⟨h, ew⟩, ?_⟩
    rintro z ⟨hz, he⟩
    apply patch_ext c 1 (hz.trans h.symm)
    intro j
    fin_cases j
    · exact congrFun (he.trans ew.symm) 1
    · simp [ratio_self]
    · exact congrFun (he.trans ew.symm) 0

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
