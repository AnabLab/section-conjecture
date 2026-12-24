import SectionConjecture.LogBound.TorusActions.Cast
import SectionConjecture.LogBound.TorusActions.Cocycle

/-!
# The common marking on the two coefficient spaces

Match the moving D variables with the selected input coordinates of [S]
as in Addendum `prop:L202` (2).
-/

namespace SectionConjecture.LogBound.TorusActions

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm
open PathCoordinates Marking MvPolynomial

namespace Endpoint

variable {K : Type} [Field K] {h n : ℕ} [NeZero n] (s : Shape)
  (e : s.Y ≃ Fin h) {y : s.Q → Kˣ} (a b c : Endpoint n y)

/-- The selected entries, with their path indices. -/
def selected (z : s.Q → Kˣ) : Points h K :=
  fun i => Additive.ofMul (z (s.sel (e.symm i)))

omit [NeZero n] in
/-- The selected roots lie over the same point independently of the marking. -/
theorem selected_power :
    n • selected s e a.r = selected s e y := by
  funext i
  exact congrArg Additive.ofMul (a.power (s.sel (e.symm i)))

/-- The path mark of the common torus variables. -/
def onPath : Mark h n (selected s e y) :=
  marking a.primitive _ (selected_power s e a)

/-- The action on the D input of the scalar system for these roots. -/
def change : AddAut (s.Pin → ZMod n) :=
  action s (ratio a b) (offsets a b)

/-- The scalar change is exactly the path change on all D coefficients. -/
theorem same (x : s.Pin → ZMod n) :
    read s e (change s a b x) =
      (a.ratio b).val ^ s.D • aeval ((onPath s e a).coords (onPath s e b)) (read s e x) :=
  comparison s e _ _ a.primitive b.primitive (a.generator b)
    (selected_power s e a) (selected_power s e b) (fun i => a.root b (s.sel (e.symm i))) x

include e in
/-- No dependence on a marking in the middle, on the entire polynomial block. -/
theorem twice (x : s.Pin → ZMod n) :
    change s b c (change s a b x) = change s a c x := by
  apply read_injective s e
  rw [same, same, same, map_smul, Mark.aeval_comp, smul_smul, through a b c,
    Units.val_mul, mul_pow, mul_comm]

end Endpoint

end
end SectionConjecture.LogBound.TorusActions
