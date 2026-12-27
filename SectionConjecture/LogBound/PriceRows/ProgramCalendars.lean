import SectionConjecture.LogBound.PriceRows.ProgramModes
import SectionConjecture.LogBound.ThermalSamples.PriceBoards

/-!
# The clocks of the active alternatives

Proof-PrescribedRows §§3, 6–7. Choose the sampling constants once.
At each sufficiently large scale all active exponents admit a
calendar. For each replica take the finite intersection of their
rounding conditions with the start for the two dyadic orders.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter Topology Flags Scales RowLaws PriceBounds
open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison
open Construction HodgeBounds.FourierGates WindowRounding

namespace Scales.Band

variable {B : Band} {N : ℕ}

def ProgramMode.exponent (x : B.ProgramMode N) : ℝ := x.val.val.2.1

theorem ProgramMode.admitted (x : B.ProgramMode N) :
    B.admits x.val.val.1 x.exponent :=
  (B.mem_alternatives.mp x.val.property).1

end Scales.Band

namespace PriceRows.ProgramModes

variable {B : Band} {N k : ℕ} {v : Parameters} {z : Regime}

abbrev Calendars (B : Band) (N k : ℕ) (z : Regime) :=
  ∀ x : B.ProgramMode N, WindowCalendar z k x.exponent

/-- The scale threshold precedes the depth, packet and choice of
replica. It uses only the upper endpoint of the band. -/
theorem eventually_calendars (B : Band) (z : Regime) (hz : 1 - B.δ / 2 ≤ z.βmax) :
    ∀ᶠ k : ℕ in atTop, ∀ N, Nonempty (Calendars B N k z) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (WindowCalendar.eventually z)]
    with k hk N
  exact ⟨fun x => (hk x.exponent (x.admitted.2.2.trans hz)).some⟩

variable (M : ProgramModes v B N k) (V : Calendars B N k z) (j : ℕ)

/-- Numerical conditions needed at every raw index in this replica. -/
def Ready (n : ℕ) : Prop :=
  M.orders.start ≤ n ∧ ∀ x : B.ProgramMode N,
    let w := (V x).raw j
    Pick k ((k : ℝ) ^ x.exponent) (signal k (j + 3)) z.lo z.hi (tick n)
      (w.window n) (w.size n) ∧
    (w.window n : ℕ) ∈ Options k ((k : ℝ) ^ x.exponent) z.lo z.hi

theorem eventually_ready : ∀ᶠ n in atTop, M.Ready V j n := by
  refine (eventually_ge_atTop _).and (eventually_all.mpr fun x => ?_)
  filter_upwards [(V x).due j, (V x).picks j] with n hn hp
  exact ⟨hn, hp.1⟩

/-- Leave room for the additional arithmetic conditions on this packet. -/
def start (delay : ℕ) : ℕ :=
  max delay (eventually_atTop.mp (M.eventually_ready V j)).choose

variable {M V j} {delay n : ℕ}

theorem ready (hn : M.start V j delay ≤ n) : M.Ready V j n :=
  (eventually_atTop.mp (M.eventually_ready V j)).choose_spec n ((le_max_right _ _).trans hn)

theorem three (M : ProgramModes v B N k) (V : Calendars B N k z) (j delay : ℕ) :
    3 ≤ M.start V j delay :=
  M.orders.three.trans (ready (M := M) (V := V) (j := j) (delay := delay) le_rfl).1

/-- Boundedness is at the fixed arithmetic scale, independently of
the cloud index and the replica. -/
theorem bounded (V : Calendars B N k z) (x : B.ProgramMode N) :
    ∃ W : ℕ, ∀ j, ∀ᶠ n in atTop, (((V x).raw j).window n : ℕ) ≤ W := by
  obtain ⟨W, hW⟩ := exists_nat_gt (2 * z.lo / z.hi * (k / (k : ℝ) ^ x.exponent))
  refine ⟨W, fun j => ?_⟩
  filter_upwards [(V x).picks j] with n hn
  exact_mod_cast (WindowCalendar.count_le (r := z) hn.1).trans hW.le

end PriceRows.ProgramModes
end
end SectionConjecture.LogBound
