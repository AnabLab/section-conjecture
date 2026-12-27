import SectionConjecture.LogBound.SeedEstimates.DetectorQuotient
import SectionConjecture.LogBound.SeedEstimates.OrdinaryCategory
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.DetectorCriterion

/-!
# The two arrows into the original object of the ordinary detector test

For #2721 and #3672, step 6c, trperiod 1129–1155. Fix the target on
the initial desk before choosing a detector. The unit inclusion is
horizontal and injective there. Only the source of the factor map lives
on the later desk of the residue quotient.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period FlagRealization Ordinary Matrix

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    [IsDirectedOrder (Subtype P)] {ok : Inputs P} {d : Subtype P}
    {X : SystemData}

/-- This arrow is independent of the order of detection. Its monicity at
the generic field follows from the period square at the desk's zero mark. -/
theorem Ordinary.Model.starts_map (M : Model ok) (f : Pass d.1 X.X.H)
    (sound : X.X.V.Sound) (u : Starts X) (mono : u.Mono) :
    let a := (u.pull f).dR.map d.1.val
    M.C.Map M.C.unit (M.obj ⟨d, X.X.V.pull f⟩) a ∧
    Horizontal 0 ((X.X.V.pull f).matrix d.1.val) a ∧ Function.Injective a.mulVec := by
  intro a
  have start : ∃ v : ((Panel.tate 2 X.X.H 0).pull f).Map (X.X.V.pull f),
      v.dR.map d.1.val = a ∧ v.Mono := ⟨u.pull f, rfl, mono⟩
  have unit : (Panel.tate 2 X.X.H 0).pull f = Panel.tate 2 d.1.toHall 0 := by
    simp only [Panel.tate, Panel.pull_powers]
  rw [unit] at start
  obtain ⟨v, he, hm⟩ := start
  rw [← he]
  refine ⟨?_, ?_, ?_⟩
  · have m := (M.maps _ _ _).mpr (Object.map_of_panel (D := d) v)
    simpa only [Matrix.mul_one] using M.C.map_comp m (M.unit d)
  · have fits : (Panel.tate 2 d.1 0).Fits (Panel.tate 2 d.1 0).conn := by
      rw [Panel.tate, Panel.powers_conn]
      exact Panel.Fits.powers _
    have hor := Detector.horizontal_of_constant fits (sound.pull f).conn d.1.val _ _ v.comm
    have zero : (Panel.tate 2 d.1 0).matrix d.1.val = 0 := by
      funext δ
      exact Panel.powers_matrix _ _ _
    rwa [zero] at hor
  · apply (injective_mulVec_map_iff _ (algebraMap K ℂ)).mp
    rw [Desk.embed_matrix]
    apply minj_of_mul (A := ((X.X.V.pull f).P d.1.zero).val)
    rw [v.comm]
    exact minj_mul ((injective_mulVec_map_iff ..).mpr hm) (minj_gl _)

variable {n : FI} {Y : HodgeEstimate n} {w : DetectorData X Y} {f : Pass d.1 X.X.H}

/-- Together with `Q.factor_horizontal` this gives the map from the
playable quotient to the fixed target in the forcing category. -/
theorem Detector.QuotientData.factor_in_model (Q : Detector.QuotientData (D := d.1) w f)
    (M : Model ok) (e : P Q.E) :
    M.C.Map (M.obj ⟨⟨Q.E,e⟩, Q.Q⟩) (M.obj ⟨d, X.X.V.pull f⟩) (Q.g.dR.map Q.E.val) := by
  apply (M.maps _ _ _).mpr
  refine ⟨⟨Q.E,e⟩, le_rfl, Q.i, ?_⟩
  rw [Object.atDesk_refl]
  exact ⟨Q.g, rfl⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
