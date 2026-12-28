import SectionConjecture.LogBound.CurveAnchor.Target
import SectionConjecture.LogBound.KummerPanel.Four
import SectionConjecture.LogBound.PeriodFlags.JetBuilt
import SectionConjecture.LogBound.SeedBridge.RelativePull

/-!
# The Kummer panels on the common test desk

The detector tests in #2721 use the pullback of each original panel.
The monomial construction in #2719 takes the unit and logarithm on
the desk itself. Keep the logarithm along the marked pass, including
the corresponding dyadic root choices.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems

variable {H D : Hall} {y : H.Aˣ} {z : C(H.Mark, ℂ)}
    (hz : ∀ s, Complex.exp (z s) = H.eval s y) (p : Pass D H)

include hz

/-- The same continuous logarithm, with no new initial value. -/
theorem log_on_pass (s : D.Mark) :
    Complex.exp ((z.comp p.lift) s) = D.eval s (Units.map p.ψ.toMonoidHom y) :=
  CurveAnchor.exp_image hz p s

/-- The dyadic root transport is the one computed on the desk. -/
theorem system_pull : (system hz).pull p =
    system (y := Units.map p.ψ.toMonoidHom y) (z := z.comp p.lift) (log_on_pass hz p) := by
  apply ArithmeticSystem.ext
  · funext s t r
    apply Units.ext
    have eq := CurveAnchor.target_tr hz p (.id D) s t r
    rw [Panel.pull_id] at eq
    exact eq.trans (kummerPanel_tr (y := Units.map p.ψ.toMonoidHom y)
      (z := z.comp p.lift) (log_on_pass hz p) s t r).symm
  · funext s t e
    rfl

theorem kummerPanel_pull : (kummerPanel hz).pull p =
    kummerPanel (y := Units.map p.ψ.toMonoidHom y) (z := z.comp p.lift) (log_on_pass hz p) := by
  apply Panel.ext
  · apply HodgeSystem.ext
    · exact system_pull hz p
    · rfl
  · rfl

/-- The rescaled panel used by the actual detector family, including
both transport laws, the period matrices and the Hodge flags. -/
theorem fourPanel_pull : (fourPanel hz).pull p =
    fourPanel (y := Units.map p.ψ.toMonoidHom y) (z := z.comp p.lift) (log_on_pass hz p) := by
  apply Panel.ext
  · apply HodgeSystem.ext
    · change changeBasis ((system hz).pull p) fourth = changeBasis _ fourth
      rw [system_pull hz p]
    · rfl
  · rfl

end SectionConjecture.LogBound.KummerPanel

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration KummerPanel PlaneAnchor

variable {H S D : Hall} {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L]

/-- In the coordinates of the tests over the desk, the generators
are the actual pulled panels. Keep their original logarithms and
the three arrows of the curve span. -/
theorem builtJet_on_pass {h d R : ℕ} {A : Panel 2 S (Unit ⊕ Fin h)}
    {U : Panel 2 S J} {Y : Panel 2 S I} {V : Panel 2 S L} (s : SpanMaps U Y V A)
    (f : Pass D S) (q : Pass D H)
    {P : Panel 2 D (Request h d)} {Q : Panel 2 D (Request h (R-1))}
    {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    (hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j))
    (hh : 0 < h) {B : Panel 2 D (Unit ⊕ Fin h)}
    (boundary : CommonBoundary (y := fun j => Units.map q.ψ.toMonoidHom (y j))
      (z := fun j => (z j).comp q.lift) (fun j => log_on_pass (hz j) q) B)
    (powerA : PolynomialPower (A.pull f) d P) (powerB : PolynomialPower B (R-1) Q) :
    Built (Y.pull f) (fun j => (fourPanel (hz j)).pull q) (jetSum (R := R) P Q) := by
  simp only [fourPanel_pull]
  exact builtJet_of_span (R := R) (s.pull f)
    (y := fun j => Units.map q.ψ.toMonoidHom (y j))
    (z := fun j => (z j).comp q.lift) (fun j => log_on_pass (hz j) q)
    hh boundary powerA powerB

end SectionConjecture.LogBound.PeriodFlags
