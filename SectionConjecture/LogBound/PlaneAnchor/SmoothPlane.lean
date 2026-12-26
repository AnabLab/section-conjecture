import OAI.NumberTheory.Transcendence.Geo.An.Polynomial
import OAI.NumberTheory.Transcendence.Geo.An.SFTPlots
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global

/-!
# Smooth paths on an affine plane curve

A pair of generators of the coordinate algebra suffices to test smoothness.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Clock

open AlgebraicGeometry Filter
open OAI.NumberTheory.Transcendence.Analytic

/-- Smoothness of both affine coordinates gives smoothness as a plot of the fibre. -/
theorem smoothAt_plane {Y : SchFT ℂ} [IsAffine Y.X]
    {g : ℝ → Y.pt (Sp.pt (RingHom.id ℂ))} {t : ℝ}
    (X Y' : Γ(Y.X, ⊤))
    (gen : Function.Surjective (MvPolynomial.eval₂Hom (Sp.adj Y.π) ![X, Y']))
    (hx : SmoothAt (fun u => (g u).val.evalΓ X) t)
    (hy : SmoothAt (fun u => (g u).val.evalΓ Y') t) :
    SmoothAt g t := by
  rw [regAt_subtype, ← Y.X.toSpecΓ.regAt_pt_comp_iff, Sp.regAt_point_iff]
  simp only [Scheme.pt.toRingHom_pt_toSpecΓ]
  rw [regAt_pi']
  filter_upwards [hx.eventually, hy.eventually] with u hu hv
  intro r
  obtain ⟨P, rfl⟩ := gen r
  simp only [MvPolynomial.map_eval₂Hom]
  refine RegAt.mvEval₂Hom P (fun c => ?_) (fun i => ?_)
  · have e (v) : Y.π.pt (g v).val = Sp.pt (RingHom.id ℂ) := (g v).property
    simp only [RingHom.comp_apply, Scheme.pt.evalΓ_adj, e]
    exact regAt_const
  · fin_cases i
    · exact hu
    · exact hv

end SectionConjecture.LogBound.PlaneAnchor.Clock
