import SectionConjecture.LogBound.AbelianPanel.Bounds
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Operations
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.AdicTransport

/-!
# The Tate-zero panel of a geometric point

The identity family over a Hall, in degree zero, carries the unit in Betti cohomology at every
mark and the pullback of the normalized unit in de Rham cohomology. In these two frames its
panel is the Tate panel of exponent zero (C2.17 of the plan on issue #2721). The transport of
the degree-zero arithmetic class is a hypothesis.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems GeometricFamilies
open Arch Deep IteratedPeriods IteratedPeriods.Etale
open SectionConjecture.LogBound.AbelianPanel

namespace PointTate

/-- The structure morphism of the identity family is smooth. -/
private lemma smooth_base (S : Scheme.{0}) : Smooth (SFT.base S).π := by
  change Smooth (𝟙 _)
  infer_instance

/-- The structure morphism of the identity family is projective. -/
private lemma projective_base (S : Scheme.{0}) : IsProjective (SFT.base S).π := by
  change IsProjective (𝟙 _)
  infer_instance

/-- The identity family over a Hall has a good compactification: itself. -/
private lemma compatible (H : Hall) : Compatible (single (SFT.base (Sp H.A))) :=
  have := smooth_base (Sp H.A)
  have := projective_base (Sp H.A)
  Compatible.single (SnPair.compact (SFT.base (Sp H.A)))

/-- The unit at every mark is a flat marking of the identity family. The type ascription makes
the cell syntactically the one of `point_tate`. -/
private def marking (H : Hall) :
    Marking H Unit (single (SFT.base (Sp H.A)) : Cell (SFT (Sp H.A))) 0 where
  b s := pointBetti (H.seat (H.loc s))
  flat a j := by
    let e := (H.seat.comp H.loc).comp a
    obtain ⟨z, hz⟩ := (singleS (SFT.anProbe e) ℚ 0 (SFT.base (Sp H.A))).surjective
      (Betti.constClass _ (1 : ℚ))
    refine ⟨z, fun t => (singleB _ ℚ 0 (SFT.base (Sp H.A))).injective ?_⟩
    rw [pointBetti_apply]
    refine (PeriodRelations.Tame.single_ev _ e t z).trans ?_
    rw [hz]
    erw [singleB_unitB, Betti.pullH_constClass]

/-- The unit is unchanged when a fibre is rewritten along an equality of points. -/
private lemma remark_unit {H : Hall} {x y : H.Pt} (e : x = y) :
    Marking.remark (X := single (SFT.base (Sp H.A))) (i := 0) e (unitB (H.seat x) ℚ 1) =
      unitB (H.seat y) ℚ 1 := by
  subst e
  rfl

/-- The mixed Hodge structure of the unit is the pure one of type `(0, 0)`. -/
private lemma fits_step (H : Hall) (s : H.Mark) :
    FitsMHS (H.seat (H.loc s)) (pointBetti (H.seat (H.loc s))) (Groups.MHS.step Unit 0) := by
  have := smooth_base (Sp H.A)
  have := projective_base (Sp H.A)
  have := CohomologyFiberLaws.holds
  obtain ⟨M, hM⟩ := (CohomologyFiberLaws.mhs (pointBetti (H.seat (H.loc s)))).exists
  obtain ⟨w₀, w₁, f₀, f₁⟩ := single_bounds (s := (H.loc s).toRingHom) hM
  have : M = Groups.MHS.step Unit 0 := by
    apply Groups.MHS.ext
    · funext w
      rcases lt_or_ge w 0 with h | h
      · rw [w₀ w h, Groups.MHS.step_W, Groups.stepW, add_zero, ite_eq_right h.not_ge]
      · rw [w₁ w h, Groups.MHS.step_W, Groups.stepW, add_zero, ite_eq_left h]
    · funext p
      rcases lt_or_ge 0 p with h | h
      · rw [f₁ p h, Groups.MHS.step_F, Groups.stepF, ite_eq_right h.not_ge]
      · rw [f₀ p h, Groups.MHS.step_F, Groups.stepF, ite_eq_left h]
  subst this
  exact @hM

/-- Every vector of the marking is the unit. -/
private lemma marking_b (H : Hall) (s : H.Mark) (j : Unit) :
    (marking H).b s j = unitB (H.seat (H.loc s)) ℚ 1 :=
  pointBetti_apply _ j

/-- Transport along `γ` carries the étale lift of one Betti class to that of another. The
geometric points are variables here, so that `Hall.port` and `toGeomPt` are compared once, as
arguments, and not inside the étale towers (which is very slow for the kernel). -/
private def Carries {A : Type} [CommRing A] {X : Cell (SchFT A)} {i : ℤ} (p : ℕ)
    [Fact p.Prime] (h : LisseCohomology X) {q q' : (Sp A).GeomPt} (l : X.Leg q) (l' : X.Leg q')
    (γ : EtPath q q') {x y : (Sp A).pt ℂ} {t : (Sp q.Ω).pt ℂ} {t' : (Sp q'.Ω).pt ℂ}
    (e : q.hom.pt t = x) (e' : q'.hom.pt t' = y) (v : X.HB x ℚ i) (w : X.HB y ℚ i) : Prop :=
  (h.transportTower p i l l' γ).rat (l.arrow.etLift p i e v) = l'.arrow.etLift p i e' w

/-- If transport preserves the étale lifts of a family of Betti classes, then it preserves the
étale vectors of a marking by these classes. -/
private lemma transport_et {p : ℕ} [Fact p.Prime] {H : Hall} {X : Cell (SFT (Sp H.A))} {i : ℤ}
    (b : ∀ x : (Sp H.A).pt ℂ, X.HB x ℚ i)
    (ht : ∀ (h : LisseCohomology X) {x y : (Sp H.A).pt ℂ} (l : X.Leg (toGeomPt x))
      (m : X.Leg (toGeomPt y)) (γ : EtPath (toGeomPt x) (toGeomPt y)),
      (h.transportTower p i l m γ).rat (l.arrow.etLift p i (pt_idC x) (b x)) =
        m.arrow.etLift p i (pt_idC y) (b y))
    (m : Marking H Unit X i) (hm : ∀ s j, m.b s j = b (H.seat (H.loc s)))
    (h : LisseCohomology X) (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t))
    (l : X.Leg (H.port (H.loc s))) (l' : X.Leg (H.port (H.loc t))) (j : Unit) :
    (h.transportTower p i l l' r).rat (m.et p s l j) = m.et p t l' j := by
  have key : Carries p h l l' r (pt_idC (H.seat (H.loc s))) (pt_idC (H.seat (H.loc t)))
      (b (H.seat (H.loc s))) (b (H.seat (H.loc t))) :=
    (show Carries p (q := toGeomPt (H.seat (H.loc s))) (q' := toGeomPt (H.seat (H.loc t)))
      h l l' r (pt_idC _) (pt_idC _) (b _) (b _) from ht h l l' r)
  rw [Marking.et, Marking.et, hm, hm]
  exact key

/-- The marking by units defines the arithmetic Tate system of exponent zero, once its étale
class is transported to itself. -/
private lemma arithmetic (H : Hall)
    (ht : ∀ (h : LisseCohomology (single (SFT.base (Sp H.A))))
      {x y : (Sp H.A).pt ℂ}
      (l : (single (SFT.base (Sp H.A))).Leg (toGeomPt x))
      (m : (single (SFT.base (Sp H.A))).Leg (toGeomPt y))
      (γ : EtPath (toGeomPt x) (toGeomPt y)),
      (h.transportTower 2 0 l m γ).rat (l.arrow.etLift 2 0 (pt_idC x) (unitB x ℚ 1)) =
        m.arrow.etLift 2 0 (pt_idC y) (unitB y ℚ 1)) :
    (marking H).DefinesArithmeticTransport (ArithmeticSystem.tate 2 H 0) := by
  have := BettiMarkingLaws.holds
  refine ⟨(BettiMarkingLaws.sound H
    (BettiMarkingLaws.solid (compatible H))).toLisseCohomology, fun s t e j => ?_,
    fun s t r l l' j => ?_⟩
  · rw [Fintype.sum_unique, marking_b, marking_b, remark_unit, ArithmeticSystem.powers_shift,
      Units.val_one, Matrix.one_apply, ite_eq_left (Subsingleton.elim _ _), one_smul]
  · rw [Fintype.sum_unique, ArithmeticSystem.powers_tr, zpow_zero, (scalarPadic Unit).map_one,
      Units.val_one, Matrix.one_apply, ite_eq_left (Subsingleton.elim _ _), one_smul]
    exact transport_et (fun x => unitB x ℚ 1) ht (marking H) (marking_b H) _ s t r l l' default

/-- The period of the unit is one, the Tate period to the exponent zero. -/
private lemma period (H : Hall) {d : Basis Unit H.A ((single (SFT.base (Sp H.A))).HN 0)}
    (hd : ∀ j, d j = (Along.singleCart (SFT.Cart.base (Sp.map (algebraMap H.E H.A)))).pullN
      0 (fieldUnit H j)) (s : H.Mark) :
    FitsPeriod (H.seat (H.loc s)) ((marking H).b s) d ((Panel.tate 2 H 0).P s) := by
  have h := @unit_period_mark H s
  rw [← funext hd] at h
  have e : (Panel.tate 2 H 0).P s = 1 := by
    rw [Panel.powers_P, neg_zero, zpow_zero, map_one]
  rw [e]
  exact @h

end PointTate

/-- The point with both canonical generators gives the Tate-zero panel, assuming
transport of its degree-zero arithmetic class. -/
theorem point_tate (H : Hall)
    (ht : ∀ (h : LisseCohomology (single (SFT.base (Sp H.A))))
      {x y : (Sp H.A).pt ℂ}
      (l : (single (SFT.base (Sp H.A))).Leg (toGeomPt x))
      (m : (single (SFT.base (Sp H.A))).Leg (toGeomPt y))
      (γ : EtPath (toGeomPt x) (toGeomPt y)),
      (h.transportTower 2 0 l m γ).rat (l.arrow.etLift 2 0 (pt_idC x) (unitB x ℚ 1)) =
        m.arrow.etLift 2 0 (pt_idC y) (unitB y ℚ 1)) :
    let T := single (SFT.base (Sp H.A))
    Compatible T ∧ ∃ (m : Marking H Unit T 0) (d : Basis Unit H.A (T.HN 0)),
      m.DefinesPeriodFrame d (Panel.tate 2 H 0) ∧
      (∀ s, m.b s = pointBetti (H.seat (H.loc s))) ∧
      ∀ j, d j = (Along.singleCart (SFT.Cart.base (Sp.map (algebraMap H.E H.A)))).pullN
        0 (fieldUnit H j) := by
  obtain ⟨d, hd⟩ := pointFrame H
  refine ⟨PointTate.compatible H, PointTate.marking H, d, ?_, fun _ => rfl, hd⟩
  exact ⟨⟨PointTate.arithmetic H ht, PointTate.fits_step H⟩, PointTate.period H hd⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative
