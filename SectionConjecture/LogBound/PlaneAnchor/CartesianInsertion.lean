import SectionConjecture.LogBound.PlaneAnchor.AffineInsertion
import SectionConjecture.LogBound.PlaneAnchor.TotalAffine

/-!
# The affine slice of the projective total space

The map of a Cartesian fibre into the total space retains its projective
coordinate. On a path representative, that coordinate is already
determined by evaluation of the two affine sections.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.Completion

open AlgebraicGeometry Node

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {U : Set (S × G × ℂ)}
    {F : Pencil S G} {d : ℕ} {c : S × G × ℂ → Terms d → ℂ}
    (D : Completion F U c) {t : S × G × ℂ}
    {R : Type} [CommRing R] [IsNoetherianRing R] (a : Terms d → R)
    {Y : SchFT ℂ} {φ : R →+* ℂ}
    (b : SFT.Cart (Sp.map φ) Y (patch a 1))
    (h : (Sp.map φ).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt φ)

/-- Insertion commutes with the inclusion used in the measured marking. -/
theorem cartesian (i : C((model a).sft.pt (Sp.pt φ), total U c))
    (hi : ∀ q, (i q).val = (t, (model a).j.pt q.val))
    (ht : t ∈ U) (v : Y.ratPt) (z : F.fibre t)
    (hv : (v.val.evalΓ (b.hom.appTop.hom (ratio a 1 2)),
      v.val.evalΓ (b.hom.appTop.hom (ratio a 1 0))) = z.val) :
    i ((((incl a 1).an _).comp (b.an h)) v) = D.j (Pencil.insert ht z) := by
  apply Subtype.ext
  rw [hi]
  apply Prod.ext
  · exact (D.base (Pencil.insert ht z)).symm
  · exact (affine_insertion a b h v hv).unique (D.rep (Pencil.insert ht z))

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.Completion
