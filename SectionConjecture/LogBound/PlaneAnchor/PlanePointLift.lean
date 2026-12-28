import OAI.NumberTheory.Transcendence.Geo.An.CutOut
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry CategoryTheory

variable {S T : Scheme.{0}} {ι : Type} [Finite ι] (Z : PSpace.Embedded S ι)
    {M : Type} [TopologicalSpace M]

/-- Lift a continuous family of solutions in projective coordinates.
The endpoint test uses the same projective coordinates. -/
theorem plane_point_lift (b : C(M, S.pt ℂ)) (p : C(M, (PSpace ι).pt ℂ))
    (h : ∀ t, p t ∈ Z.image (b t)) :
    ∃ g : C(M, Z.X.pt ℂ), (∀ t, Z.π.pt (g t) = b t) ∧ (∀ t, Z.j.pt (g t) = p t) ∧
      ∀ t y, Z.π.pt y = b t → Z.j.pt y = p t → g t = y := by
  choose g hg hp using fun t => Z.mem_image_iff.mp (h t)
  have hc : Continuous g := by
    apply Z.isEmbedding.continuous_iff.mpr
    exact (b.continuous.prodMk p.continuous).congr fun t =>
      Prod.ext (hg t).symm (hp t).symm
  exact ⟨⟨g, hc⟩, hg, hp, fun t y hy hj =>
    Z.pt_ext ((hg t).trans hy.symm) ((hp t).trans hj.symm)⟩

/-- The same lift in an already chosen cartesian model. -/
theorem plane_point_lift_cart {f : T ⟶ S} {W : SFT T} (a : SFT.Cart f W Z.sft)
    (b : C(M, T.pt ℂ)) (p : C(M, (PSpace ι).pt ℂ))
    (h : ∀ t, p t ∈ Z.image (f.pt (b t))) :
    ∃ g : C(M, W.X.pt ℂ), (∀ t, W.π.pt (g t) = b t) ∧
      (∀ t, Z.j.pt (a.hom.pt (g t)) = p t) ∧
      ∀ t y, W.π.pt y = b t → Z.j.pt (a.hom.pt y) = p t → g t = y := by
  let V : PSpace.Embedded T ι :=
    ⟨W.X, W.π, a.hom ≫ Z.j, MorphismProperty.of_isPullback
      (isPullback_prodLift_of_isPullback a.pb Z.j) Z.closed⟩
  have hv (t : M) : p t ∈ V.image (b t) := by
    rw [PSpace.Embedded.image_baseChange (W := V) (Z := Z) a rfl]
    exact h t
  obtain ⟨g, hg, hp, hu⟩ := plane_point_lift V b p hv
  refine ⟨g, hg, fun t => ?_, fun t y hy hj => hu t y hy ?_⟩
  · exact (Scheme.pt.pt_comp a.hom Z.j (g t)).symm.trans (hp t)
  · exact (Scheme.pt.pt_comp a.hom Z.j y).trans hj

end SectionConjecture.LogBound.PlaneAnchor
