import SectionConjecture.LogBound.SeedEstimates.RealizedScalar

/-!
# Prescribe the scalar shifts before the prefix chart

Fxstart 34–41 and trperiod 1240. Recover the energy from the common
band. The output monomials have no energy summand. The other entries
use the energy of the moving display on this same register.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ScalarColumns

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds DigitWindows Groups MarkedWires JointPlan JointPlan.Centres
open TorusSelection.Coverage
open scoped Grid Alphabet

variable (V T W : FI) (h d R : ℕ) (b : CentralBand)

set_option quotPrecheck false in
local notation "sys₁" => FactorialColumns.systems V T W h d R

/-- The marker on the long register. This is fixed at the issue, with
no free choice of the output permutation or the energy. -/
def registerMarker : Long sys₁ → ℝ
  | .inl (.inl j) => 200 * (R : ℝ) + (b.twist + R - 200 * R) + 200 * j.2.degree
  | .inl (.inr _) => 200 * (R : ℝ) + (b.twist + R - 200 * R)
  | .inr (.inl _) => 200 * (R : ℝ) + (b.twist + R - 200 * R)
  | .inr (.inr (.inl _)) => 200 * (R : ℝ) + (b.twist + R - 200 * R)
  | .inr (.inr (.inr (.inl _))) => 200 * (R : ℝ) + (b.twist + R - 200 * R)
  | .inr (.inr (.inr (.inr j))) => 200 * (j.val.degree : ℝ)

/-- The shared scalar test of the two bookings. The actual band of the
program determines the output order and the preimage shifts. -/
def AtRegister {k η J ε : ℝ} {S : ScheduleTemplates} {v : Program k η J ε}
    {L : Region} (stops : S.Sources v) (c : stops.Support)
    (top : IssuedTop sys₁ (FactorialColumns.longPower V T W h d R) L v) : Prop :=
  WithMarkers stops c (registerMarker V T W h d R b) top

end SectionConjecture.LogBound.SeedEstimates.ScalarColumns
end
