import SectionConjecture.LogBound.TorusCovariance.Chain
import SectionConjecture.LogBound.JointFlags.Labels

/-!
# The contragredient permutation for the ordered product

Appendix `sec:junction`. Use the characters of `JointFlags` on the
original group of input and output columns.
-/

namespace SectionConjecture.LogBound.TorusCovariance

noncomputable section

open OAI.LinearAlgebra.Matrix (permuteJets)
open OAI.Analysis.Fourier OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm FourierFrames Matrix
open Equiv (Perm)
open PowerSeries

open JointFlags TorusActions

variable {s : Shape} {n : ℕ} (I : Type)

/-- Action of the wire matrix before passing to labels. -/
def onWires (g : GL s.Wire (ZMod n)) : AddAut (s.Wire → ZMod n) :=
  (GeneralLinearGroup.toLin g).toLinearEquiv.toAddEquiv

/-- Evaluate the forward action on columns. -/
theorem onWires_apply (g : GL s.Wire (ZMod n)) (x : s.Wire → ZMod n) :
    onWires g x = g.val *ᵥ x := rfl

/-- Contragredient permutation, repeated independently at every position. -/
def dual (s : Shape) (n : ℕ) : GL s.Wire (ZMod n) →*
    Perm (Labels (s.Wire → ZMod n) I) where
  toFun g := repeatDual I (onWires g)
  map_one' := by
    have e : onWires (1 : GL s.Wire (ZMod n)) = AddEquiv.refl _ := by
      ext x
      rw [onWires_apply, Units.val_one, one_mulVec]
      rfl
    rw [e]
    rfl
  map_mul' g f := by
    have e : onWires (g * f) = (onWires f).trans (onWires g) := by
      ext x
      rw [onWires_apply, Units.val_mul, ← mulVec_mulVec]
      rfl
    rw [e]
    rfl

/-- Pairing with the forward wire change recovers exactly the old label. -/
theorem pairing (g : GL s.Wire (ZMod n)) (x : Labels (s.Wire → ZMod n) I)
    (j : I) (z : s.Wire → ZMod n) :
    dual I s n g x j (g.val *ᵥ z) = x j z :=
  congrArg (x j) ((onWires g).symm_apply_apply z)

end
end SectionConjecture.LogBound.TorusCovariance
