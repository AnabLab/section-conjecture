import SectionConjecture.LogBound.JointPlan.Centres.DisplayBand
import SectionConjecture.LogBound.Active.Indices

/-!
# Moving markers for the transferred display band

For the root shift in #3888 and the scalar length in trrank 268,
use the same standard part of the energy on both displays.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.AlgebraicGeometry.ZilberPink Nonstandard Restriction

/-- Read the actual transferred twist in the coordinates of the moving marker.
The integer shift depends on the band chosen before transfer. -/
theorem displayBand_st_twist (R P : ℕ) (energy B extra : ℝ) :
    ∀ᵂ M, ∀ {ι : Type} (μ : ι → ℝ) (j : ι),
      twistMarker R (st (☆energy : ★ℝ)) μ j =
        μ j + st (☆((displayBand R P energy B extra).twist) : ★ℝ) := by
  eventually M =>
  intro ι μ j
  have e : (☆((displayBand R P energy B extra).twist) : ★ℝ) =
      200 * (R : ★ℝ) + ☆energy - R := by
    rw [‡(Active.Stage.cast_nat R)]
    transfer
    rfl
  have hE : Limited (☆energy : ★ℝ) := ‡(limited_fixed energy)
  have hR : Limited (R : ★ℝ) := Limited.natCast R
  have h200 := (Limited.ofNat 200).mul hR
  rw [e, (h200.add hE).st_sub hR, h200.st_add hE, (Limited.ofNat 200).st_mul hR]
  simp [twistMarker]

end SectionConjecture.LogBound.JointPlan.Centres
