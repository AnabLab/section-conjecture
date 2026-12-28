import SectionConjecture.LogBound.AbelianPanel.DivisionAlong
import SectionConjecture.LogBound.AbelianPanel.DivisionFibreProjection

/-!
# The division path at an individual complex mark

For #2720, relativepaths 23–53. The division point is specified on
this fibre alone. Its displacement is the projection of the supplied
logarithm divided by the order. The resulting formula is valid before
any comparison of paths on the arithmetic base.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems
open Cell Geo AGp

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} (v : H.Mark)
    (D : G.pt (Sp.pt ((H.eval v).comp (algebraMap H.E H.A))))

private lemma division_endpoint (i : Option Unit)
    (P : G.pt (Sp.pt ((H.eval v).comp (algebraMap H.E H.A))))
    (hi : divisionMarks (H.eval v) D i = divisionSection (H.eval v) P) :
    ((fibreCart G v).pt (hol_pt_comp (fibre_base H))
      (TwoMarks.endpoint (T := fibreGroup G v) (RingHom.id ℂ)
        (divisionMarks (H.eval v) D) i)).val = P.val := by
  apply Scheme.pt.ext
  rw [AGp.Cart.pt_val, TwoMarks.endpoint_apply, AGp.val_symm_rawEquiv, SFT.pt_val,
    Scheme.pt.hom_pt, Scheme.pt.hom_pt, hi]
  change (Sp.map (RingHom.id ℂ) ≫ _) ≫ (divisionCart G (H.eval v)).alg.hom = _
  rw [Sp.map_id, Category.id_comp, divisionSection_cart]

private lemma same_zero {s t : (Sp H.E).pt ℂ} (e : s = t) :
    (0 : G.pt s).val = (0 : G.pt t).val := by
  subst t
  rfl

variable [ExpTheory]

lemma division_displacement (w : G.Lie (base H)) (hw : (G.exp (base H) w).val = D.val) :
    (fibreGroup G v).exp (Sp.pt (RingHom.id ℂ))
      (((fibreCart G v).d (hol_pt_comp (fibre_base H))).symm w) =
    TwoMarks.endpoint (T := fibreGroup G v) (RingHom.id ℂ) (divisionMarks (H.eval v) D) (some ()) -
      TwoMarks.endpoint (T := fibreGroup G v) (RingHom.id ℂ) (divisionMarks (H.eval v) D) none := by
  apply ((fibreCart G v).pt (hol_pt_comp (fibre_base H))).injective
  rw [AGp.Cart.pt_exp, LinearEquiv.apply_symm_apply, map_sub]
  have h₀ := division_endpoint v D none 0 rfl
  rw [AGp.pt.ext (h₀.trans (same_zero (G := G) (congrArg Sp.pt (eval_ground v)))), sub_zero]
  exact AGp.pt.ext (hw.trans (division_endpoint v D (some ()) D rfl).symm)

variable (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (N : ℕ) (L : E.total.Lie (base H)) (hL : E.total.exp (base H) L = atMark E.total Z v)

omit [ExpTheory] in
private lemma division_differential (hn : N ≠ 0) :
    N • ((fibreCart G v).d (hol_pt_comp (fibre_base H))).symm
        ((N : ℂ)⁻¹ • E.p.d (base H) L) =
      (fibreProjection E v).d (Sp.pt (RingHom.id ℂ))
        (((fibreCart E.total v).d (hol_pt_comp (fibre_base H))).symm L) := by
  apply ((fibreCart G v).d (hol_pt_comp (fibre_base H))).injective
  rw [map_nsmul, LinearEquiv.apply_symm_apply, (fibreProjection_cart E v).d,
    LinearEquiv.apply_symm_apply, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn)]

set_option maxHeartbeats 400000 in
/-- Pulling back any finite class along the chosen division point
gives the boundary multiple measured by the original logarithm. -/
theorem division_at_mark (hg : G.Good) (hn : N ≠ 0)
    (hD : N • D = G.map (H.eval v) (Sp.pt_map _ _) (E.p.pt _ Z))
    (hw : (G.exp (base H) ((N : ℂ)⁻¹ • E.p.d (base H) L)).val = D.val)
    {R : Type} [CommRing R] (hN : (N : R) = 0)
    (a : (relative (E.p.pt _ Z)).HB (H.seat (H.loc v)) R 1) :
    let g := divisionAlong (H.eval v) (E.p.pt _ Z) N D hD
    let e := hol_pt_comp (RingHom.id_comp (H.eval v))
    g.pullB R 1 e a = logRead E Z v L hL R a • g.pullB R 1 e
      (δB (H.seat (H.loc v)) R (TwoMarks.diff (abelianMarks (E.p.pt _ Z)))
        (show (0 : ℤ) + 1 = 1 from rfl) (unitB _ R 1)) := by
  intro g e
  let p := TwoMarks.lineRoute (T := fibreGroup G v) (RingHom.id ℂ)
    (divisionMarks (H.eval v) D) _ (division_displacement v D _ hw)
  refine (divisionAlong_finite (H.eval v) (E.p.pt _ Z) N D hD e R hg
    (fibreProjection E v) (fibreProjection_marks E Z v) p (logRoute v Z L hL) ?_ hN a).trans ?_
  · unfold p logRoute TwoMarks.lineRoute
    erw [pathLog_straight (G := fibreGroup G v) (s := Sp.pt (RingHom.id ℂ)),
      pathLog_straight (G := fibreGroup E.total v) (s := Sp.pt (RingHom.id ℂ))]
    exact division_differential v E N L hn
  · rw [fibreProjection_read E Z v L hL]
    rfl

end SectionConjecture.LogBound.AbelianPanel
