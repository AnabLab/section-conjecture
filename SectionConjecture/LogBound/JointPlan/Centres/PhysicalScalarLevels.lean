import SectionConjecture.LogBound.JointPlan.Centres.PhysicalBlockFrame

/-!
# The displaced scalar model at every level

The independent coefficient copy is translated before applying the
centred correction. This gives the inverse frame test, including
levels above the jet order, on the entire long scalar register.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires Restriction Matrix MarkedSystems.FormalFlags
open scoped Alphabet

theorem uncut_ambientTape (Z : Systems) (F : Tape ℂ Z.moving.α) (G : Tape ℂ (LongScalar Z)) :
    uncut Z (ambientTape Z F G) = ModuleFlag.plus F G := by
  funext k
  apply Submodule.ext
  exact mem_ambientTape Z F G k

variable {W I X O : FI} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData (systems W h d R I X O).shape H} {arc : Bool}
    {b : Location A arc} (E : Extension b)

local notation "L" => LongScalar (systems W h d R I X O)

variable (C : (LongScalar (systems W h d R I X O) → ℂ) →ₗ[ℂ] (O.α → ℂ))
    (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : ℂ) (x n : X.α → ℂ) (o : O.α → ℂ)

private theorem scalarVector_add_pure (a : O.α → ℂ) :
    scalarVector (W := W) D i t x n o + scalarPure a =
      scalarVector (W := W) D i t x n (o + a) := by
  change scalarVector (W := W) D i t x n o + scalarVector (W := W) 0 0 0 0 0 a = _
  funext l
  rcases l with ((l | l) | ⟨⟩ | l | l | l)
  · exact add_zero (D l)
  · exact add_zero (i l)
  · exact add_zero t
  · exact add_zero (x l)
  · exact add_zero (n l)
  · rfl

/-- The sign here is the sign of the forward frame. -/
theorem scalarModel_push :
    push (liftScalarMatrix C) (splitScalarFrame E).tape =
      push ((splitScalarFrame E).mat * liftScalarMatrix (centredScalarCorrection E C))
        (std (splitScalarDegree A)) := by
  rw [← liftScalarMatrix_centre, push_mul] <;> rfl

/-- Applying the inverse gives the translated output plus the
correction evaluated on the translated copy and the ordinary inputs. -/
theorem scalarModel_mem (kill : ∀ z, C (scalarPure z) = 0) (k : ℤ) :
    scalarVector (W := W) D i t x n o ∈ push (liftScalarMatrix C) (splitScalarFrame E).tape k ↔
    E.copyStep k D ∧ ((R : ℤ) < k → i = 0 ∧ t = 0 ∧ x = 0 ∧ n = 0) ∧
    ∀ j, ((A.outputColumns j).val.degree : ℤ) < k →
      centredOut A E.output o j + centredScalarCorrection E C
        (scalarVector (W := W) (centredCoeff E.endpoint D) i t x n 0) j = 0 := by
  have ignore : C (scalarVector (W := W) D i t x n o) =
      C (scalarVector (W := W) D i t x n 0) := by
    have e := scalarVector_add_pure (W := W) D i t x n 0 o
    rw [zero_add] at e
    rw [← e, map_add, kill, add_zero]
  have centred : centredScalarCorrection E C
      (scalarVector (W := W) (centredCoeff E.endpoint D) i t x n 0) =
      centredOut A E.output (C (scalarVector (W := W) D i t x n o)) := by
    rw [centredScalarCorrection, LinearMap.comp_apply, LinearMap.comp_apply, scalarRecentre_vector,
      centredCoeff_neg_centredCoeff, map_zero, ignore]
  rw [mem_liftScalarMatrix_iff _ kill, scalarVector_add_pure, splitScalarFrame_mem, centred]
  unfold Extension.scalarDormant
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  change (∀ j, ((A.outputColumns j).val.degree : ℤ) < k →
    centredOut A E.output (o + C (scalarVector (W := W) D i t x n o)) j = 0) ↔ _
  rw [map_add] <;> rfl

/-- An inverse-frame computation for a proposed physical scalar tape
suffices for the exact identification required by the column estimate. -/
theorem scalarModel_eq (kill : ∀ z, C (scalarPure z) = 0) (G : Tape ℂ L)
    (read : ∀ k D i t x n o, scalarVector (W := W) D i t x n o ∈ G k ↔
      E.copyStep k D ∧ ((R : ℤ) < k → i = 0 ∧ t = 0 ∧ x = 0 ∧ n = 0) ∧
      ∀ j, ((A.outputColumns j).val.degree : ℤ) < k →
        centredOut A E.output o j + centredScalarCorrection E C
          (scalarVector (W := W) (centredCoeff E.endpoint D) i t x n 0) j = 0) :
    G = push (liftScalarMatrix C) (splitScalarFrame E).tape := by
  funext k
  apply Submodule.ext
  intro v
  obtain ⟨D, i, t, x, n, o, rfl⟩ := exists_scalarVector v
  exact (read k D i t x n o).trans (scalarModel_mem E C D i t x n o kill k).symm

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
