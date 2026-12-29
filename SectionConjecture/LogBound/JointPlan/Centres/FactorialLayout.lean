import SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
import SectionConjecture.LogBound.MarkedWindows.PhysicalTape

/-!
# The scalar layout on the fixed seven-extra-coordinate register

Proof-Bands §4, trrank 66–83 and trwindow 314–358. The duplicate
columns use requests, while the scalar program uses bounded
monomials. Identify the two indexings without any change to the
coordinates at the output or the two smaller lists.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

noncomputable section

open OAI.NumberTheory.Transcendence Groups PolyAction PadicSchanuel
open RegisterMatch MarkedWindows FixedColumns FinalReturns Coding.OutputJets
open scoped Classical

/-- Same exponent vector on both sides of the duplicate register. -/
def requests (h d : ℕ) : Request h d ≃ Mon (Fin h) d where
  toFun x := ⟨Finsupp.equivFunOnFinite.symm x.exp, by
    rw [Finsupp.degree_eq_sum]
    exact x.bound⟩
  invFun y := ⟨y.val, by
    rw [← Finsupp.degree_eq_sum]
    exact y.le⟩
  left_inv x := rfl
  right_inv y := by
    apply Mon.ext
    change Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite y.val) = y.val
    exact Finsupp.equivFunOnFinite.symm_apply_apply _

variable (V T W : FI) {h R : ℕ} (d : ℕ) (hR : 1 < R)
  (sel : Fin h → V.α) (anchor : Fin h)

/-- The layout parameter list. The selector takes its values in
the original point slots. -/
def parameters : Parameters where
  moving := W
  y := FI.of (Fin h)
  q := outputSpace V
  equations := equations V T R
  inputs := inputs V R
  sel j := .inl (.inl (sel j))
  anchor := anchor
  R := R
  large := hR

/-- The actual layout for the joint marked system. -/
def layout : Layout (systems V T W h d R)
    (parameters V T W hR sel anchor).model (Request h d) (2 * R - 2) where
  dup := Equiv.prodCongr (Equiv.refl _) (requests h (R - 1))
  slots := Equiv.refl _
  sides := Equiv.refl _
  coeff := {
    toFun m := ⟨m.val, by
      exact lt_of_le_of_lt m.le (show 2 * R - 2 < 2 * R - 1 by omega)⟩
    invFun m := ⟨m.val, by
      exact Nat.le_of_lt_succ (lt_of_lt_of_le m.property
        (show 2 * R - 1 ≤ 2 * R - 2 + 1 by omega))⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  common _ := rfl
  anchor := anchor
  positive := hR
  degree := by
    change 2 * R - 2 < 2 * R - 1
    omega

variable (a : PhysicalTape V (parameters V T W hR sel anchor) (Request h d))

/-- The first receiver motion is literally on the register with
the cleared equation slots and the enlarged output coordinates. -/
theorem first_motion :
    FinalReturns.tape (layout V T W d hR sel anchor) a.q a.w a.r = a.firstTape := rfl

/-- Retaining the first operation and adding the second is also
compatible with the identification of the duplicate register. -/
theorem second_motion :
    FinalReturns.tape (layout V T W d hR sel anchor) (a.q + a.added) a.w a.r =
      a.secondTape := rfl

end
end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
