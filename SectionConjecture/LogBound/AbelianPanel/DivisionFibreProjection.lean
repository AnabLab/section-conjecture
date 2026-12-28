import SectionConjecture.LogBound.AbelianPanel.DivisionFibre

/-!
# The extension projection on the complex division fibre

For #2720, relativepaths 23–53. Relate the ordinary Betti pullback
on the fibre to the logarithmic functional on the original panel,
including for finite coefficients.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems
open Cell Geo AGp

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} (E : G.VecExt)
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A))) (v : H.Mark)

abbrev fibreProjection : fibreGroup E.total v ⟶ fibreGroup G v :=
  (E.p.baseChange (toE H)).baseChange (Sp.map (H.eval v))

lemma fibreProjection_cart :
    (fibreCart E.total v).Comm (fibreCart G v) (fibreProjection E v) E.p :=
  ((AGp.comm_baseChange (E.p.baseChange (toE H)) (Sp.map (H.eval v))).trans
    (AGp.comm_baseChange E.p (toE H))).cast _

private lemma projection_square :
    ((overHall E.total).cart (Sp.map (H.eval v))).Comm
      ((overHall G).cart (Sp.map (H.eval v))) (fibreProjection E v).alg
      (E.p.alg.baseChange (toE H)) := by
  rw [fibreProjection, AGp.baseChange_alg, AGp.baseChange_alg]
  exact SFT.comm_baseChange _ _

lemma fibreProjection_marks (i : Option Unit) :
    fieldMarks Z (H.eval v) i ≫ (fibreProjection E v).alg =
      fieldMarks (E.p.pt _ Z) (H.eval v) i := by
  have h := (fieldMarks_comm Z (H.eval v) i).comp (projection_square E v)
  have eq : abelianMarks Z i ≫ E.p.alg.baseChange (toE H) = abelianMarks (E.p.pt _ Z) i := by
    cases i with
    | none => exact section_zero E.p
    | some a => cases a; exact section_map E.p Z
  rw [eq] at h
  exact h.unique (fieldMarks_comm _ _ i)

lemma fibreProjection_comm :
    (fieldAlong Z (H.eval v)).Comm (fieldAlong (E.p.pt _ Z) (H.eval v))
      (TwoMarks.mapSections (fibreProjection E v).alg (fibreProjection_marks E Z v))
      (extensionMap E Z) := by
  unfold fieldAlong TwoMarks.along TwoMarks.mapSections extensionMap onSections
  exact Along.comm_coneMap _ _ _ _ (Along.comm_id _) (Along.comm_singleCart (projection_square E v))

variable [ExpTheory] (L : E.total.Lie (base H)) (e : E.total.exp (base H) L = atMark E.total Z v)

/-- Evaluate after projection on the fibre or after projection on the
whole family, in the same chosen coefficients. -/
lemma fibreProjection_read {R : Type} [CommRing R]
    (a : (relative (E.p.pt _ Z)).HB (H.seat (H.loc v)) R 1) :
    TwoMarks.read (fieldMarks Z (H.eval v)) _ R (logRoute v Z L e)
      (pullB _ R 1 (TwoMarks.mapSections (fibreProjection E v).alg (fibreProjection_marks E Z v))
        ((fieldAlong (E.p.pt _ Z) (H.eval v)).pullB R 1
          (hol_pt_comp (RingHom.id_comp (H.eval v))) a)) =
      logRead E Z v L e R a := by
  exact congrArg (TwoMarks.read (fieldMarks Z (H.eval v)) _ R (logRoute v Z L e))
    ((fibreProjection_comm E Z v).pullB R 1 (hol_pt_comp (RingHom.id_comp (H.eval v))) a)

end SectionConjecture.LogBound.AbelianPanel
