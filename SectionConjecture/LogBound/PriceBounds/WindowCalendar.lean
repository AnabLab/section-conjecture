import SectionConjecture.LogBound.PriceBounds.WindowRounding
import SectionConjecture.LogBound.Construction.Disks

/-!
# The prescribed board at all replicas

Proof-PrescribedRows §3 and Proof-NativePanel §4. Use the uniform
thresholds from the chosen regime and the signal at the paired
replica. The calendar is fixed before the cloud. The cloud then
determines a single board with the same raw counts, including the
width, which can grow with the cloud index.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceBounds

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison
open HodgeBounds.FourierGates Construction WindowRounding

variable {k S H R θ s : ℝ} {U : Ultrafilter ℕ} {r : Regime}

private theorem tick_ratio (h : 0 < H) (hR : 0 < R) (hS : 0 < S) (B : ℕ) :
    ∀ᶠ b in atTop, (B : ℝ) ≤ H * R / (tick b * S) := by
  have hz : 0 < H * R / S / (B + 1) := by positivity
  filter_upwards [tick_tendsto.eventually_le_const hz] with b hb
  have ht := tick_pos b
  refine (show (B : ℝ) ≤ B + 1 by linarith).trans ?_
  rw [div_mul_eq_div_div_swap]
  exact (le_div_iff₀ ht).mpr (by
    rw [mul_comm ((B : ℝ) + 1)]
    exact (le_div_iff₀ (by positivity : 0 < (B : ℝ) + 1)).mp hb)

/-- One prescription for every paired replica of this alternative.
The threshold for the scale is independent of the exponent. -/
structure WindowCalendar (r : Regime) (k s : ℝ) where
  large : 1 < k
  exponent : s ≤ r.βmax
  ready : r.Ready k
  raw : ℕ → Calendar
  due : ∀ m, (raw m).Due k (k ^ s) (signal k (m + 3)) r.lo r.hi

namespace WindowCalendar

theorem eventually (r : Regime) :
    ∀ᶠ k in atTop, ∀ s ≤ r.βmax, Nonempty (WindowCalendar r k s) := by
  have h := r.thresholds.choose_spec.choose_spec
  filter_upwards [eventually_gt_atTop (1 : ℝ), r.eventually_ready,
    eventually_calendar h.1 h.2.1 r.upper] with k hk hr hc s hs
  choose w hw using fun m : ℕ => hc s hs _ (signal_pos hk (m + 3))
  exact ⟨⟨hk, hs, hr, w, hw⟩⟩

variable (v : WindowCalendar r k s) (m : ℕ)

/-- Each valid rounding has these counts, regardless of the
particular calendar used to choose it. -/
theorem picks :
    ∀ᶠ b in atTop,
      (↑((v.raw m).window b) : ℕ) ∈ Options k (k ^ s) r.lo r.hi ∧
      ∀ P l, Pick k (k ^ s) (signal k (m + 3)) r.lo r.hi (tick b) P l →
        P = ((v.raw m).window b : ℕ) ∧ l = ((v.raw m).size b : ℕ) := by
  have hk := zero_lt_one.trans v.large
  have hS := Real.rpow_pos_of_pos hk s
  have hR := signal_pos v.large (m + 3)
  have h := r.thresholds.choose_spec.choose_spec
  filter_upwards [v.due m, tick_ratio h.1 hR hS 1, tick_ratio h.2.1 hR hk 1]
    with b hb hx hy
  rw [Nat.cast_one] at hx hy
  exact ⟨options hb hk hS h.1 h.2.1 (tick_pos b) hx hy, fun _ _ h' => unique h' hb⟩

/-- The chosen window count on this cloud, fixed simultaneously
with the eventual raw width. -/
structure BoardAt (U : Ultrafilter ℕ) where
  count : ℕ+
  stable : ∀ᶠ b in U, (v.raw m).window b = count
  fits : ((v.raw m).board count).Fits k (k ^ s) (signal k (m + 3)) r.lo r.hi U tick
  free : U.toFilter ≤ atTop

theorem board (hU : U.toFilter ≤ atTop) : Nonempty (v.BoardAt m U) := by
  obtain ⟨p, hp, hf⟩ := (v.due m).settle U hU
  exact ⟨⟨p, hp, hf, hU⟩⟩

namespace BoardAt

variable {v m} (a : v.BoardAt m U)

/-- The board used for the angular calculation. -/
def board : Board ℕ := (v.raw m).board a.count

theorem speed : a.board.Speed := (v.due m).speed _

/-- Both counts agree with any independent choice on the successful
cloud. This statement also remembers the exact raw rounding. -/
theorem exact_counts :
    ∀ᶠ b in U,
      Pick k (k ^ s) (signal k (m + 3)) r.lo r.hi (tick b) a.board.P (a.board.m b) ∧
      ∀ P l, Pick k (k ^ s) (signal k (m + 3)) r.lo r.hi (tick b) P l →
        P = a.board.P ∧ l = a.board.m b := by
  filter_upwards [a.stable, (v.due m).filter_mono a.free] with b he hb
  rw [he] at hb
  exact ⟨hb, fun _ _ h => unique h hb⟩

theorem options : a.board.P ∈ Options k (k ^ s) r.lo r.hi := by
  obtain ⟨b, he, hp⟩ := (a.stable.and ((v.picks m).filter_mono a.free)).exists
  rw [he] at hp
  exact hp.1

/-- The board has a diverging total number of sampling modes even
though the number of windows has been fixed. -/
theorem many : Tendsto a.board.N U.toFilter atTop := by
  have hS := Real.rpow_pos_of_pos (zero_lt_one.trans v.large) s
  have hR := signal_pos v.large (m + 3)
  refine tendsto_atTop.mpr fun B => ?_
  have ht := tick_ratio r.thresholds.choose_spec.choose_spec.1 hR hS B
  filter_upwards [a.exact_counts, ht.filter_mono a.free] with b hb he
  change B ≤ a.board.P * a.board.m b
  exact_mod_cast he.trans hb.1.lowerN

end BoardAt
end WindowCalendar
end
end SectionConjecture.LogBound.PriceBounds
