import SectionConjecture.LogBound.RankProfiles.Table
import SectionConjecture.LogBound.RankTests.System
import SectionConjecture.LogBound.UnitGrid.Transfer
import SectionConjecture.LogBound.Register.Labels

/-!
# One realization of the column tests and the two comparisons

Sections 14–17, Theorem 19.1 (`thm:pair5`), §23.8. Keep the labels,
weights and both sets of probes on the given successful arithmetic
schedule. A local test is before simultaneous specialization of
the units. The length bounds are for finite batches.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.Realization

noncomputable section

open OAI.NumberTheory.Transcendence.Groups
open Flags DigitBlocks ScalarCopy MeasuredFlags Active Stage

variable {s : Survey} {r : s.Schedule} {u v : ℕ → ℕ}
variable {p c h d R t m N : ℕ} [Fact p.Prime] {δ : ℝ}

/-- Finite tests on the retained scales. Both lists use the same
calibration and the same six stage means. All four common flags
are read from P. The arc flag is read from Q. -/
structure Measurements (p : ℕ) [Fact p.Prime] (r : s.Schedule) (u v : ℕ → ℕ)
    (c h d R t m N : ℕ) (δ : ℝ) where
  U : Ultrafilter (Stage u v c)
  good : Tendsto Stage.world U.toFilter World.good
  g : Calibration r
  sync : indices good = g.l
  A : g.Amplitudes
  I : FI
  J : FI
  L : FI
  M : FI
  D : Diagram h d
  a : ℕ → Registers
  [mainA : ∀ k, Alphabet (D.A k)]
  [mainB : ∀ k, Alphabet (D.B k)]
  [arcA : ∀ k, Alphabet (a k).A]
  [arcB : ∀ k, Alphabet (a k).B]
  b : Labels (fun j => (D.r (r.scale j)).f) I J
  e : Labels (fun j => (a (r.scale j)).f) L M
  P : States D.r r.scale u v c
  Q : States a r.scale u v c
  H : Ranks.Hodge h d R
  y : Stage u v c → RankProfiles.Data
  rows : RankProfiles.Entries s.band H U y D b e P Q
  hs : D.s ≤ m
  i : ℕ
  j : ℕ
  hb : b.Depth r.scale (indices good) i
  he : e.Depth r.scale (indices good) j
  hN : max (Labels.exponent I J i) (Labels.exponent L M j) ≤ N
  z : Charts D P Q U
  comparison : z.Local t (UnitGrid.Later p A δ)

/-- From the finite calculations to the system at this time and
accuracy. In particular there is no constant to choose after either
the grid limit or the selection of units. -/
theorem Measurements.system (w : Measurements p r u v c h d R t m N δ)
    (sq : ∀ n, u n = r.scale n ^ 2) :
    Nonempty (System h d R t (Active.floor s.band) (cap (m + 4) N) δ) := by
  let _ := w.mainA
  let _ := w.mainB
  let _ := w.arcA
  let _ := w.arcB
  obtain ⟨_, hη, T⟩ := w.rows.tests
  exact T.system hη w.sync w.A (.of_forall sq) w.hs w.hb w.he w.hN w.z
    (UnitGrid.transfer w.good w.comparison)

variable {K : ℕ → ℕ} {α : ℝ} {W : ℕ → Prop} {band : Scales.Band}
variable {x : Scales.Rounded K α W}

/-- The survey precedes the schedule. Its estimates are at fixed
list depth. On any retained schedule the common and arc tests must
use its own markings, phase and successful replicas. -/
structure Preparation (p : ℕ) [Fact p.Prime] (band : Scales.Band)
    (x : Scales.Rounded K α W) (h d R t m N : ℕ) (δ : ℝ) where
  survey : Survey
  range_eq : survey.band = band
  scale_eq : survey.scale = x.k
  estimates : survey.Estimates
  measured : ∀ r : survey.Schedule, ∃ c, Nonempty (Measurements p (Register.schedule r x)
    (Register.retained r x).k (Register.retained r x).depth c h d R t m N δ)

/-- Exhaust the arithmetic lists, then use the paired tests on
the square-root labels of those very scales. -/
theorem Preparation.system (w : Preparation p band x h d R t m N δ) :
    Nonempty (System h d R t (Active.floor band) (cap (m + 4) N) δ) := by
  obtain ⟨r⟩ := w.survey.schedule w.estimates
  obtain ⟨_, ⟨a⟩⟩ := w.measured r
  rw [← w.range_eq]
  exact a.system fun n => (Register.scales r x w.scale_eq n).2

end
end SectionConjecture.LogBound.Realization
