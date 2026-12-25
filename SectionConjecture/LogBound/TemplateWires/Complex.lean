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

include T hx in
/-- The Walsh gate fixes the complex origin. -/
theorem run_wing_cellO : run (wing X c) (cellO W X) = cellO W X := by
  rw [← T.ghz_zero, T.ghz_unitary _ _ hx]
  intro i
  rw [mat_wing, Config.conjTranspose_walsh, Config.walsh_mul]

include hx in
/-- The two-wire midpoint identity in the complex cells: the midpoint of the doubled
input and its shear is the template of width `a ≤ t` times the extra factor. Addendum,
Lemma 22.1 (W3). -/
theorem complex_chord (h : a ≤ t) :
    let z := T.ghz X a a ⊠ T.ghz X (2*t-a) (2*t-a)
    CAT.chord z (run (GHZ.shear X c) z) CAT.halfTime =
      T.ghz X a t ⊠ run (wing X c) (T.ghz X t (2*t-a)) := by
  intro z
  have hm := T.shear_chord hx c (show a ≤ 2*t-a by linarith) CAT.halfTime le_rfl
  rwa [CAT.coe_halfTime, show a + 1/2 * (2*t-a-a) = t by ring,
    show 2*t-a - 1/2 * (2*t-a-a) = t by ring] at hm

include hx in
/-- The extra factor of the midpoint is centred at the complex origin. Addendum,
Lemma 22.1 (W4). -/
theorem complex_balanced : Balanced (cellO W X) (run (wing X c) (T.ghz X t (2*t-a))) := by
  have hb := (T.balanced_ghz X t (2*t-a)).run (wing X c)
  rwa [run_wing_cellO T hx c] at hb

include hx in
/-- The squared distance of the extra factor from the complex origin. -/
theorem complex_dist_sq (h : a ≤ t) :
    dist (run (wing X c) (T.ghz X t (2*t-a))) (cellO W X) ^ 2 =
      X.rate / 2 * ((2*t-a) ^ 2 + t ^ 2) := by
  rw [← run_wing_cellO T hx c, dist_run, ← T.ghz_zero, T.dist_ghz_sq hx (by linarith) le_rfl,
    sub_zero, sub_zero, add_comm]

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
  rw [doubled _ z _ o _ (complex_chord T hx c h) (complex_balanced T hx c) n,
    complex_dist_sq T hx c h]

end
end SectionConjecture.LogBound.TemplateWires
