import SectionConjecture.LogBound.PlaneAnchor.LocusChart
import SectionConjecture.LogBound.PlaneAnchor.PlaneEvaluation
import SectionConjecture.LogBound.PlaneAnchor.MarkedPlane
import SectionConjecture.LogBound.PlaneAnchor.NeckPieces

/-!
# One affine evaluation on the entire sheet

Lift the plane locus to the chosen Cartesian chart once. The same map
evaluates all numerators on the regular arcs and in the necks. Partial
derivatives are taken in the total space and tested on vertical vectors.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry Topology MvPolynomial PlaneAnchor.Node
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] (P : MarkedPlane H n)
    {s : H.Mark} {Y : SchFT ℂ} (b : SFT.Cart (Sp.map (H.eval s)) Y P.V)
    (h : (Sp.map (H.eval s)).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt (H.eval s))
    {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {t : S × G × ℂ} {B : n → (S × G × ℂ) × ℂ × ℂ → ℂ}

set_option maxHeartbeats 320000 in
include h in
/-- The derivative hypotheses are the fibre identities for the polynomial
equation. Coprimality comes from the marked plane itself. -/
theorem sheet_evaluation
    (emb : IsEmbedding fun u : P.V.X.pt ℂ => (P.V.π.pt u, u.evalΓ P.x, u.evalΓ P.y))
    (image : ∀ z : ℂ × ℂ, z ∈ F.fibre t ↔ ∃ v : P.V.pt (Sp.pt (H.eval s)),
      v.val.evalΓ P.x = z.1 ∧ v.val.evalΓ P.y = z.2)
    (f : MvPolynomial (Fin 2) H.A) (g : n → MvPolynomial (Fin 2) H.A)
    (hp : P.p = planeEval P.V P.x P.y (pderiv 1 f))
    (hq : P.q = -planeEval P.V P.x P.y (pderiv 0 f))
    (ha : ∀ j, P.A j = planeEval P.V P.x P.y (g j))
    (partials : ∀ z : F.fibre t,
      fderiv ℂ F.equation (t, z.val) (0, 1, 0) = eval₂ (H.eval s) ![z.val.1, z.val.2] (pderiv 0 f) ∧
      fderiv ℂ F.equation (t, z.val) (0, 0, 1) = eval₂ (H.eval s) ![z.val.1, z.val.2] (pderiv 1 f))
    (num : ∀ (z : F.fibre t) j, B j (t, z.val) = eval₂ (H.eval s) ![z.val.1, z.val.2] (g j)) :
    ∃ k : F.fibre t ≃ₜ Y.pt (Sp.pt (RingHom.id ℂ)),
      AffineEvaluation (Y := Y) F t B ⟨k, k.continuous⟩
        (b.hom.appTop.hom P.x) (b.hom.appTop.hom P.y)
        (b.hom.appTop.hom P.p) (b.hom.appTop.hom P.q) (fun i => b.hom.appTop.hom (P.A i)) := by
  obtain ⟨k, coords⟩ := locus_chart b h P.x P.y emb (F.fibre t) image
  have der (z : F.fibre t) := plane_partials_cart b h P.x P.y (k z) f
    (congrArg Prod.fst (coords z)) (congrArg Prod.snd (coords z))
    (partials z).1 (partials z).2
  refine ⟨k, P.cop.map b.hom.appTop.hom, coords, ?_, ?_, ?_⟩
  · intro z
    rw [hp]
    exact (der z).1
  · intro z
    rw [hq]
    exact (der z).2
  · intro z j
    change (k z).val.evalΓ (b.hom.appTop.hom (P.A j)) = _
    rw [ha j, eval_plane_cart b h, num z j]
    obtain ⟨hx, hy⟩ := Prod.mk.inj (coords z)
    rw [hx, hy]

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
