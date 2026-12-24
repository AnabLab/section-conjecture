import SectionConjecture.LogBound.PlacementMean.Double
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws

/-!
# Two ordinary wires give a template in the price system

Addendum, Lemma 22.1 (W3)–(W4). Start from the two wires of
temperatures `a` and `2t-a`. Apply the midpoint law in the
price system and bound the surplus flag by its exact distance.
The placement gate acts only on the surplus register.
-/

namespace SectionConjecture.LogBound.TemplateWires

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.ShiftedLattice
open PlacementMean

variable {ι : Type} {a t : ℝ}


open FlagTests
variable [OperatorBounds] {C : PriceSystem ι} {X : Safe C.mood}
  (w : FlagTemplateLaws C) (hx : X.Warm) (c : ∀ i, AddCommGroup (X i))

include w hx in
/-- The same expression gives every tapped interval with these
ends, including a degenerate interval. -/
theorem hall (h : a ≤ t) (n : ℕ) :
    let z := C.ghz X a a ⊠ C.ghz X (2*t-a) (2*t-a)
    let o := hallO C X
    dist ((program n).value (fun i =>
      run (operators (FlagTests.shear X c) n i) (pad o z n)))
      (C.ghz X a t ⊠ amp o n) ^ 2 =
        (X.rate / 2 * ((2*t-a) ^ 2 + t ^ 2)) / 2 ^ n := by
  intro z o
  have hm := w.midpoint hx c (show a ≤ 2*t-a by linarith)
  rw [show (a + (2*t-a))/2 = t by ring] at hm
  rw [doubled _ z _ o _ hm (w.balanced_flag ..) n]
  unfold o
  rw [← w.flag_zero X c, w.dist_flag_sq hx, sub_zero, sub_zero]

end
end SectionConjecture.LogBound.TemplateWires
