import SectionConjecture.LogBound.JointPlan.Centres.Frame

/-!
# The lifts of a central frame are regular

Table (17.3) in `trrank.tex`, §§21.7 and 23.8. `SignalReadings.regular` bounds the heights of a
lift population by a bound on the geometric distances, a bound on the register orders by a
power of the scale, and a bound on the number of digit intervals. For the lifts of a central
frame the last two come from the marked bands:

* the number of levels is `(S.format width).levels ε` at every scale, so it is bounded;
* `Wires.bounds`, from the two band fits at `K = w²`, bounds `#A · #B` by `w ^ F.exponent`,
  which is `Nat.card` of the registers `A × B`.

Only the distance bound, the vanishing population loss and the scale (`w → ∞`, the fits at
`w²`) remain as hypotheses.

* `Frame.regular`: from the fits of the wires.
* `Frame.regular_of_bands`: from the fits of the two marked bands.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology Flags Realization

attribute [local instance] Frame.finite Frame.metric

variable {S : MarkedWires.Shape} {h d : ℕ}

namespace Frame

variable (f : Frame S h d) {w u : ℕ → ℕ} {width ε : ℝ} (t : ℕ) {l : Filter ℕ}

/-- The registers of the presentation at every scale are finite. -/
theorem finite_registers (i : ℕ) : Finite (f.presentation w width ε i).registers.AB :=
  have := f.common.first ((S.format width).levels ε) (w i)
  have := f.common.second ((S.format width).levels ε) (w i)
  inferInstanceAs (Finite (((f.common.diagram _).A (w i)) × ((f.common.diagram _).B (w i))))

/-- **The lifts of a central frame are regular.** The bound on the number of levels and the
bound on the register orders come from the marked bands, through the fits of the wires at
`K = w²` (`Wires.bounds`). Only the distances, the population loss and the scale are
assumed. -/
theorem regular (hε : 0 < ε) (fit : (f.wires w width ε).Fits u l) (sq : ∀ j, u j = w j ^ 2)
    (hw : Tendsto w l atTop) {C : ℝ} (hx : ∀ᶠ i in l, ∀ a j, f.distance i a j ^ 2 ≤ C)
    (hg : Tendsto (f.law.loss f.good) l (𝓝 0)) : (f.lifts w width ε t).Regular l := by
  have := f.finite_registers (w := w) (width := width) (ε := ε)
  obtain ⟨-, -, ho, -, -⟩ := (f.wires w width ε).bounds hε fit sq hw
  refine SignalReadings.regular (f.presentation w width ε) w t f.law f.good f.distance
    (N := (⟨S.format width, S.format width⟩ : Bands).exponent)
    (hw.eventually (eventually_gt_atTop 1)) (.of_forall fun _ => le_rfl) ?_ hx hg
  filter_upwards [ho] with j hj
  rw [Registers.AB, Nat.card_prod]
  exact hj

/-- **The lifts of a central frame are regular**, from the fits of the two marked bands at
`K = w²`. -/
theorem regular_of_bands (hε : 0 < ε)
    (ha : ScalarCopy.Fits (f.common.band ∘ w) u l width)
    (hc : ScalarCopy.Fits (f.arc.band ∘ w) u l width) (sq : ∀ j, u j = w j ^ 2)
    (hw : Tendsto w l atTop) {C : ℝ} (hx : ∀ᶠ i in l, ∀ a j, f.distance i a j ^ 2 ≤ C)
    (hg : Tendsto (f.law.loss f.good) l (𝓝 0)) : (f.lifts w width ε t).Regular l :=
  f.regular t hε (f.common.fits w ε f.arc ha hc) sq hw hx hg

end Frame

end

end SectionConjecture.LogBound.JointPlan
