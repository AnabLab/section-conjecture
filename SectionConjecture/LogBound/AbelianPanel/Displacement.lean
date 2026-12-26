import SectionConjecture.LogBound.AbelianPanel.FieldMarks
import SectionConjecture.LogBound.AbelianPanel.GroupLine
import SectionConjecture.LogBound.AbelianPanel.Additive

/-!
# Logarithms as displacements on the marked fibre

Project the two endpoints on the complex fibre back to the group over the
ground field. This fixes both the orientation and the choice of logarithm
used in the straight path integral.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems
open Cell Geo AGp Module

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} (G : AGp (Sp H.E)) (v : H.Mark)

lemma eval_ground : (H.eval v).comp (algebraMap H.E H.A) = algebraMap H.E ℂ := by
  ext r
  exact (H.loc v).commutes' r

/-- The group over the fibre of the Hall at the chosen mark. -/
abbrev fibreGroup := (G.baseChange (toE H)).baseChange (Sp.map (H.eval v))

/-- The composite projection of the marked complex fibre. -/
def fibreCart : AGp.Cart (Sp.map (algebraMap H.E ℂ)) (fibreGroup G v) G :=
  (((G.baseChange (toE H)).cart (Sp.map (H.eval v))).comp (G.cart (toE H))).cast
    (by rw [toE, ← Sp.map_comp, eval_ground])

lemma fibreCart_hom :
    (fibreCart G v).alg.hom =
      ((overHall G).cart (Sp.map (H.eval v))).hom ≫ (G.alg.cart (toE H)).hom := rfl

lemma fibre_base (H : Hall) :
    (RingHom.id ℂ).comp (algebraMap H.E ℂ) = algebraMap H.E ℂ := rfl

variable {G} (Y : G.pt (Sp.pt (algebraMap H.E H.A)))

private lemma endpoint_over (i : Option Unit) (Z : G.pt (Sp.pt (algebraMap H.E H.A)))
    (hi : abelianMarks Y i = sectionOf G Z) :
    (fibreCart G v).pt (hol_pt_comp (fibre_base H))
      (TwoMarks.endpoint (T := fibreGroup G v) (RingHom.id ℂ) (fieldMarks Y (H.eval v)) i) =
        atMark G Z v := by
  apply AGp.pt.ext
  apply Scheme.pt.ext
  rw [AGp.Cart.pt_val, TwoMarks.endpoint_apply, AGp.val_symm_rawEquiv, SFT.pt_val,
    Scheme.pt.hom_pt, Scheme.pt.hom_pt, fibreCart_hom]
  change (Sp.map (RingHom.id ℂ) ≫ _) ≫ _ = Sp.map (H.eval v) ≫ Z.val.hom
  have eq := (fieldMarks_comm Y (H.eval v) i).eq
  rw [hi, SFT.Cart.base_hom] at eq
  rw [Sp.map_id, Category.id_comp, ← Category.assoc, eq, Category.assoc]
  exact congrArg (Sp.map (H.eval v) ≫ ·) (pullback.lift_fst ..)

variable [ExpTheory] (z : G.Lie (base H)) (hz : G.exp (base H) z = atMark G Y v)

include hz in
lemma exp_displacement :
    (fibreGroup G v).exp (Sp.pt (RingHom.id ℂ))
      (((fibreCart G v).d (hol_pt_comp (fibre_base H))).symm z) =
    TwoMarks.endpoint (T := fibreGroup G v) (RingHom.id ℂ) (fieldMarks Y (H.eval v)) (some ()) -
      TwoMarks.endpoint (T := fibreGroup G v) (RingHom.id ℂ) (fieldMarks Y (H.eval v)) none := by
  apply ((fibreCart G v).pt (hol_pt_comp (fibre_base H))).injective
  rw [AGp.Cart.pt_exp, LinearEquiv.apply_symm_apply, hz, map_sub,
    endpoint_over v Y (some ()) Y rfl, endpoint_over v Y none 0 rfl]
  change _ = _ - G.map (H.eval v) (map_eval v) 0
  rw [map_zero, sub_zero]

end SectionConjecture.LogBound.AbelianPanel
