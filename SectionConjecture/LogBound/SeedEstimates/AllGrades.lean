import SectionConjecture.LogBound.SeedEstimates.AddressDefect
import SectionConjecture.LogBound.SeedEstimates.MarkerBank

/-!
# One defect event before the grades are issued

Trcal 114–189. Use all integral markings of weight at most the grid
cutoff as the grades. This works even when there are no addresses or
no grades of length zero in the plans eventually brought to the grid.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.HodgeState

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Filter Schanuel HodgeBounds HodgeBounds.DiagramBounds
open Seating Transport Transport.PeriodCalibration Adapter
open scoped Grid Alphabet

variable [OriginalSpaceLaws] [Arena.Facts]
    {α : Type} {k : α → ℝ} {a : ∀ i, ThermalData (k i)}
    {U : Ultrafilter α} {grows : Tendsto k U atTop}
    {t : Therm} {N : ℕ} {W : Square (sequence a grows).B t}
    {B : Type} [Fintype B] (ι : B → Type)
    [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]

/-- The defect test used by the two signals, for any choice of the
grade types, marks and angle at the current height. -/
def AllGrades {k : ℝ} {a : ThermalData k} (g : GridW a t) (N : ℕ) (loss : ℝ) : Prop :=
  ∀ {R : B → ℕ → Type} (x : Marks ι R),
    (∀ θ b K q, (x θ b K q).Regular ∧ (x θ b K q).B.L ≤ N) →
    ∀ θ, (songs g x θ).Still t.width (loss * Real.log k)

/-- A single event for all grades, including those on addresses chosen
after passing to a retained index. The auxiliary enumeration uses only
the trivial marking to ensure that its length-zero grade is inhabited. -/
theorem all_grades (grid : GridBounds (sequence a grows).K N W)
    {loss : ℝ} (hl : 0 < loss) :
    ∀ᶠ i in U, AllGrades ι (a := a i) (Vec.line W i 0) N loss := by
  let R := fun (_ : α) (_ : Unit) (b : B) (_ : ℕ) =>
    {x : Smooth (ι b) // x.Regular ∧ x.B.L ≤ N}
  have start : ∀ i b, Nonempty (Σ u, R i u b 0) := by
    intro i b
    exact ⟨(), Smooth.unit (ι b), Smooth.Regular.unit, Nat.zero_le _⟩
  obtain ⟨speed, hg⟩ := grid.1
  have h := grid_at_addresses (ι := ι) (R := R) (L := N) (sequence a grows).trace hg 0
    (by simp) start (fun _ _ _ _ _ x => x.val) (fun _ _ _ _ _ x => x.property.1)
    (Eventually.of_forall fun _ _ _ _ _ x => x.property.2) hl
  filter_upwards [h] with i hi R' x hx θ b K q
  exact hi () θ b K ⟨x θ b K q, hx θ b K q⟩

end
end SectionConjecture.LogBound.SeedEstimates.HodgeState
