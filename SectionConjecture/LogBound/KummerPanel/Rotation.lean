import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.LogSectors
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.LogCoordinates

/-!
# Sign of transport around the cusp

Trmark 190–211, 306–332. Lift the positive circle by increasing the
logarithmic coordinate by one. Express the resulting frame again
in the initial marking, using the reverse dock.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped unitInterval

variable {H : Hall} {C : Cage H} (T : C.TangentialMarking) {x : H.Mark} {z : ℂ}

/-- The path of sector markings over a positive turn. -/
def positivePath (h : C.Good x z) : Path (T.atZ x z) (T.atZ x (z + 1)) where
  toFun t := T.atZ x (z + (t.val : ℂ))
  continuous_toFun := by
    have hc := continuous_const (y := x) |>.prodMk (Puiseux.positive_turn z).1
    exact T.continuous.comp_continuous hc (fun t => by
      change ‖Puiseux.q (z + (t.val : ℂ))‖ < _
      rw [((Puiseux.positive_turn z).2 t).2]
      exact h)
  source' := by simp
  target' := by simp

theorem positivePath_coord (h : C.Good x z) (t : I) :
    C.W.loc (positivePath T h t) C.w =
      Puiseux.q z * Complex.exp (2 * Real.pi * Complex.I * t.val) := by
  have h' : C.Good x (z + (t.val : ℂ)) := by
    rw [Cage.Good, ((Puiseux.positive_turn z).2 t).2]
    exact h
  exact (T.w _ _ h').trans ((Puiseux.positive_turn z).2 t).1

/-- Positive rotation of the transported labels is inverse to the
coordinate change of a single step in the sector markings. -/
theorem positive_transport {n : Type} [DecidableEq n] [Fintype n]
    (V : ArithmeticSystem 2 C.W n) (h : C.Good x z) :
    V.tr (T.atZ x z) (T.atZ x z)
      ((C.W.sail ((Path.Homotopic.Quotient.mk (positivePath T h)).map C.W.loc)).trans
        (C.W.dock (T.loc_step h)).symm) =
      (GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) (T.mon V))⁻¹ := by
  rw [V.tr_trans _ (T.atZ x (z + 1)), V.tr_sail, mul_one, V.tr_symm, V.tr_dock, T.mon_shift V h]

end SectionConjecture.LogBound.KummerPanel
