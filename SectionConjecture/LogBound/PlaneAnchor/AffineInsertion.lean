import SectionConjecture.LogBound.PlaneAnchor.PlaneRatioCharts
import OAI.NumberTheory.Transcendence.Geo.An.Arrow
import OAI.NumberTheory.Transcendence.Geo.Along.Betti

/-!
# The affine path and its point in the completed fibre

For trperiod, Lemma `lem:gen`, C2.12–15. The normalization Y,Z,X gives
the representative [y,1,x] on the very Cartesian fibre where the
differentials are measured.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry

variable {R : Type} [CommRing R] [IsNoetherianRing R] {d : ℕ} (a : Terms d → R)
    {Y : SchFT ℂ} {φ : R →+* ℂ}
    (b : SFT.Cart (Sp.map φ) Y (patch a 1))
    (h : (Sp.map φ).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt φ)

/-- The inclusion has the representative specified by the two pulled
coordinates, in projective order. -/
theorem affine_insertion (v : Y.ratPt) {z : ℂ × ℂ}
    (hv : (v.val.evalΓ (b.hom.appTop.hom (ratio a 1 2)),
      v.val.evalΓ (b.hom.appTop.hom (ratio a 1 0))) = z) :
    PSpace.Rep ((model a).j.pt ((((incl a 1).an _).comp (b.an h)) v).val)
      ![z.2, 1, z.1] := by
  let t := b.ptHomeo h v
  have hi := inChart_patch a t.val
  have he : ![z.2, 1, z.1] = PSpace.normVec 1
      ((model a).j.pt ((incl a 1).hom.pt t.val)) := by
    rw [← hv]
    funext i
    fin_cases i
    · exact eval_ratio_norm a t.val 0
    · exact hi.normVec_self.symm
    · exact eval_ratio_norm a t.val 2
  rw [he]
  exact hi.rep

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
