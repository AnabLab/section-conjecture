import SectionConjecture.LogBound.PriceBounds.WindowPrices
import SectionConjecture.LogBound.ThermalSamples.Scale

/-!
# Boards and price weights on the selected thermal cloud

Proof-PrescribedRows §3 and Proof-NativePanel §4. Use the image
filter of the thermal sample to fix the number of windows. Then
read its physical board on the original days with the price data
of the selected cloud. No extra extraction is necessary.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ThermalSamples.Sample

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison
open HodgeBounds.FourierGates Construction PriceBounds Schanuel.Pairing Schanuel.ThermalPrice

variable {k s : ℝ} {r : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (tick (τ i))} (a : Sample k U τ T)
  (v : WindowCalendar r k s) (m : ℕ)

private theorem retained {P : ℕ → Prop} (h : ∀ᶠ b in a.c.pod.b.U, P b) :
    ∀ᶠ i in U, P (τ i) := by
  rw [a.filter] at h
  exact days.mp h

/-- The board of one cloud, before a physical angle is chosen. -/
def priceBoard : v.BoardAt m a.c.pod.b.U := (v.board m a.c.free).some

/-- The clock, signal and filter are those of the chart's pod. -/
theorem fits :
    (a.priceBoard v m).board.Fits k (k ^ s) (signal k (m + 3)) r.lo r.hi
      a.c.pod.b.U a.c.pod.b.t := by
  rw [a.c.tick]
  exact (a.priceBoard v m).fits

/-- At every retained day of a common tail, the selected board has
both prescribed counts. The statement includes any independent
rounding, whether made in the table or in the geometric calculation. -/
theorem exact_counts :
    ∀ᶠ i in U,
      let w := (a.priceBoard v m).board
      Pick k (k ^ s) (signal k (m + 3)) r.lo r.hi (tick (τ i)) w.P (w.m (τ i)) ∧
      ∀ P l, Pick k (k ^ s) (signal k (m + 3)) r.lo r.hi (tick (τ i)) P l →
        P = w.P ∧ l = w.m (τ i) := by
  have h := (a.priceBoard v m).exact_counts
  exact a.retained h

/-- The physical width can still vary. The weight used in each
report, on the other hand, is the one fixed on the issued board. -/
theorem weight {α : Type} (u w : Term α) :
    ∀ᶠ i in U, Output.Family.weight u w (((v.raw m).window (τ i) : ℕ) : ℝ) =
      Output.Family.weight u w (a.priceBoard v m).board.P := by
  have h := (a.priceBoard v m).weight u w
  exact a.retained h

/-- The same choices work at every entry of a fixed finite list.
The list and the alternatives may have different exponents. -/
theorem all_counts {A : Type} [Finite A] {s : A → ℝ}
    (v : ∀ x, WindowCalendar r k (s x)) :
    ∀ᶠ i in U, ∀ x,
      let w := (a.priceBoard (v x) m).board
      ((v x).raw m).window (τ i) = (a.priceBoard (v x) m).count ∧
      Pick k (k ^ s x) (signal k (m + 3)) r.lo r.hi (tick (τ i)) w.P (w.m (τ i)) := by
  apply eventually_all.mpr
  intro x
  have h := (a.priceBoard (v x) m).stable
  exact (a.retained h).and ((a.exact_counts (v x) m).mono fun _ hi => hi.1)

end
end SectionConjecture.LogBound.ThermalSamples.Sample
