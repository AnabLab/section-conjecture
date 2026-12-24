import SectionConjecture.LogBound.PlacementMean.Double
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.System

/-!
# The two-wire calculation in the complex cells

Addendum, Lemma 22.1 (W3)–(W4). Here the extra flag is a
Walsh transform of the reversed interval. The same numerical
error applies because the Walsh gate fixes the origin and is
an isometry.
-/

namespace SectionConjecture.LogBound.TemplateWires

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.ShiftedLattice
open PlacementMean

variable {ι : Type} {a t : ℝ}


open GHZ
variable [Presentation.Sound] [HasCellAction] {W : Env ι}
  {X : ThermalReg W.thermalScale}
  (T : GHZ.System W) (hx : X.Warm) (c : ∀ i, Config (X i))

include hx in
/-- Complex calculation with the same placement and midpoint
instructions as in the price system. -/
theorem complex (h : a ≤ t) (n : ℕ) :
    let z := T.ghz X a a ⊠ T.ghz X (2*t-a) (2*t-a)
    let o := cellO W X
    dist ((program n).value (fun i =>
      run (operators (GHZ.shear X c) n i) (pad o z n)))
      (T.ghz X a t ⊠ amp o n) ^ 2 =
        (X.rate / 2 * ((2*t-a) ^ 2 + t ^ 2)) / 2 ^ n := by
  intro z o
  have hm := T.shear_chord hx c (show a ≤ 2*t-a by linarith) CAT.halfTime le_rfl
  rw [CAT.coe_halfTime, show a + 1/2 * (2*t-a-a) = t by ring,
    show 2*t-a - 1/2 * (2*t-a-a) = t by ring] at hm
  have ho : run (wing X c) o = o := by
    unfold o
    rw [← T.ghz_zero, T.ghz_unitary _ _ hx]
    intro i
    rw [mat_wing, Config.conjTranspose_walsh, Config.walsh_mul]
  have hb := (T.balanced_ghz X t (2*t-a)).run (wing X c)
  rw [show run (wing X c) (cellO W X) = o from ho] at hb
  rw [doubled _ z _ o _ hm hb n]
  rw [← ho, dist_run]
  unfold o
  rw [← T.ghz_zero, T.dist_ghz_sq hx (by linarith) le_rfl, sub_zero, sub_zero, add_comm]

end
end SectionConjecture.LogBound.TemplateWires
