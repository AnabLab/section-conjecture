import SectionConjecture.LogBound.PlaneAnchor.PlaneDifferential
import OAI.NumberTheory.Transcendence.Geo.Along.An

/-!
# Evaluating the two chart partials on a complex fibre
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry MvPolynomial

variable {R : Type} [CommRing R] {V : SchFT R} {Y : SchFT ℂ} {σ : R →+* ℂ}
  (b : SFT.Cart (Sp.map σ) Y V)
  (h : (Sp.map σ).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt σ)
  (x y : Γ(V.X, ⊤)) (u : Y.pt (Sp.pt (RingHom.id ℂ))) (F : MvPolynomial (Fin 2) R)

include h

/-- Pulling a polynomial to the fibre evaluates its coefficients through the base point. -/
theorem eval_plane_cart :
    u.val.evalΓ (b.hom.appTop.hom (planeEval V x y F)) =
      eval₂ σ ![u.val.evalΓ (b.hom.appTop.hom x), u.val.evalΓ (b.hom.appTop.hom y)] F := by
  let v := b.ptHomeo h u
  have hc : v.val.evalΓ.comp (Sp.adj V.π) = σ := by
    ext r
    rw [RingHom.comp_apply, Scheme.pt.evalΓ_adj, v.property, Sp.toRingHom_pt]
  have hv : (fun i => v.val.evalΓ (![x, y] i)) = ![v.val.evalΓ x, v.val.evalΓ y] := by
    funext i
    fin_cases i <;> rfl
  change v.val.evalΓ (eval₂Hom (Sp.adj V.π) ![x, y] F) = _
  rw [map_eval₂Hom, hc, hv]
  rfl

/-- Evaluate the two pulled sections in the order and with the signs used for the
chart density, given the analytic partials on the fibre. -/
theorem plane_partials_cart
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {G : B × ℂ × ℂ → ℂ} {s : B} {z : ℂ × ℂ}
    (hx : u.val.evalΓ (b.hom.appTop.hom x) = z.1)
    (hy : u.val.evalΓ (b.hom.appTop.hom y) = z.2)
    (dx : fderiv ℂ G (s, z) (0, 1, 0) = eval₂ σ ![z.1, z.2] (pderiv 0 F))
    (dy : fderiv ℂ G (s, z) (0, 0, 1) = eval₂ σ ![z.1, z.2] (pderiv 1 F)) :
    u.val.evalΓ (b.hom.appTop.hom (planeEval V x y (pderiv 1 F))) =
      fderiv ℂ G (s, z) (0, 0, 1) ∧
    u.val.evalΓ (b.hom.appTop.hom (-planeEval V x y (pderiv 0 F))) =
      -fderiv ℂ G (s, z) (0, 1, 0) := by
  rw [map_neg, map_neg, eval_plane_cart b h, eval_plane_cart b h, hx, hy, dx, dy]
  exact ⟨rfl, rfl⟩

end SectionConjecture.LogBound.PlaneTest
