import SectionConjecture.LogBound.MeasuredFlags.Sum
import SectionConjecture.LogBound.MeasuredFlags.Steps
import SectionConjecture.LogBound.FlagLimits.Run

/-!
# Single-flag charts and their limiting data

Lemma 15.2 and the five references in (17.3). Begin with the
actual joint measurement of the two registers. Only the positive
levels are read, including any repeated or zero terms.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.MeasuredFlags

noncomputable section

open Ranks Flags
open Shear (twice whole)
open Active Active.Stage

variable {u v w : ℕ → ℕ} {c N : ℕ} {U : Ultrafilter (Stage u v c)}
variable {r : ℕ → Registers} [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]

variable {P : States r w u v c} {hU : Tendsto Stage.world U.toFilter World.good}

/-- A chart for these actual paired levels in a fixed sample. -/
abbrev Run (σ : FlagLimits.Sampling P.both U) (e : Steps r) :=
  FlagLimits.Run σ (fun j => Register.both w (e.Y j)) e.n

/-- Choose the chart before prescribing a time. -/
theorem run (hU : Tendsto Stage.world U.toFilter World.good)
    (σ : FlagLimits.Sampling P.both U) (e : Steps r) : Nonempty (Run σ e) := by
  refine σ.run hU ?_ e.pos
  exact fun _ _ h => Register.paired_mono (fun j => e.down h (w j))

/-- A bound in terms of the number of levels and the polynomial
order exponent, fixed before selecting time and tolerance. -/
def cap (b N : ℕ) := ((b : ℝ)^2 + 1) * ((N : ℝ) + 1)

theorem cap_nonneg (b N : ℕ) : 0 ≤ cap b N := by
  unfold cap
  positivity

/-- All time readings for this particular measured flag, on the
original outer filter. -/
def Trace (U : Ultrafilter (Stage u v c)) (C z : ℝ)
    (f : ℕ → Stage u v c → Reading) : Prop :=
  0 ≤ z ∧ ∃ g : ℕ → Reading, ∀ t : ℕ,
    (g t).anchorSq ≤ (t : ℝ)^2 * C ∧ Nonempty (Geometric t C z (g t)) ∧
    Tendsto (fun q => (f t q).anchorSq) U.toFilter (𝓝 (g t).anchorSq) ∧
    Tendsto (fun q => (f t q).rms) U.toFilter (𝓝 (g t).rms)

/-- Passing to the geometric limit preserves precisely the sum of
the lengths of the levels of this flag. -/
theorem trace {σ : FlagLimits.Sampling P.both U} {e : Steps r}
    (z : Run σ e) (a : Ready P hU N) {b : ℕ} (hb : e.n ≤ b)
    {m : ℝ} (h : Reports P U e.Y e.n m) : Trace U (cap b N) m z.target := by
  obtain ⟨f, hf, rfl⟩ := h
  exact z.geometry hU e.pos a.fits hb (m := f) hf

end
end SectionConjecture.LogBound.MeasuredFlags
