import SectionConjecture.LogBound.RankTests.Table
import SectionConjecture.LogBound.MeasuredFlags.Assembly
import SectionConjecture.LogBound.ScalarCopy.Ready

/-!
# Assembling the measured system from jet tests

Sections 14–17 and Theorem 19.1. Use one jet test per ensemble
to obtain the scalar inclusion for all probes. The order exponent
comes from the two word bounds and the column counts.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.RankTests

noncomputable section

open ScalarCopy Ranks Flags DigitBlocks
open Active Stage MeasuredFlags
variable {u v w : ℕ → ℕ} {c R h d : ℕ} {U : Ultrafilter (Stage u v c)}
variable {I J L M : OAI.NumberTheory.Transcendence.Groups.FI}
variable {p : Diagram h d} [∀ k, Alphabet (p.A k)] [∀ k, Alphabet (p.B k)]
variable {a : ℕ → Registers} [∀ k, Alphabet (a k).A] [∀ k, Alphabet (a k).B]

variable {η η₀ : ℝ} {H : Ranks.Hodge h d R}
variable {hU : Tendsto Stage.world U.toFilter World.good}

/-- Even a single primary calculation must use the given product
ensemble. In particular the scalar case is its copied sublist. -/
theorem Primary.drawn {r : ℕ → Registers}
    [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]
    {b : Labels (fun j => (r (w j)).f) I J} {P : States r w u v c}
    {s : Side} {X : Restrictions (fun k => (r k).A)} {z : ℝ}
    (h : Primary s R U b P X z) : b.Drawn P U := by
  obtain ⟨_, _, _, _, h⟩ := h
  filter_upwards [h] with q hq
  obtain ⟨_, t, ht, _⟩ := hq
  exact ⟨t, ht⟩

variable {s : Survey} {r : s.Schedule} {g : Calibration r}
variable {P : States p.r r.scale u v c} {Q : States a r.scale u v c}
variable {b : Labels (fun j => (p.r (r.scale j)).f) I J}
variable {e : Labels (fun j => (a (r.scale j)).f) L M}
variable {t m i j N : ℕ} {δ : ℝ}

/-- A uniform system from the arithmetic estimates, the ten
column tests and the comparison at fixed accuracies. No limiting
length, common-data, geometric or speed hypothesis is needed. -/
theorem Tests.system (T : Tests U p b e P Q H.costs η) (hη : η₀ ≤ η ∧ η ≤ 1)
    (l : indices hU = g.l) (A : g.Amplitudes)
    (sq : ∀ᶠ n in indices hU, u n = r.scale n ^ 2) (hs : p.s ≤ m)
    (hb : b.Depth r.scale (indices hU) i) (he : e.Depth r.scale (indices hU) j)
    (hN : max (Labels.exponent I J i) (Labels.exponent L M j) ≤ N)
    (z : Charts p P Q U) (ho : z.Local t (Late A δ)) :
    Nonempty (System h d R t η₀ (cap (m + 4) N) δ) := by
  have B := T.PI.drawn.ready hU r.strictMono sq hb (max_le_iff.mp hN).1
  have D := T.G.drawn.ready hU r.strictMono sq he (max_le_iff.mp hN).2
  obtain ⟨x⟩ := B.values
  obtain ⟨y⟩ := D.values
  exact MeasuredFlags.system l A B D hs x y (T.rows hη x y) z ho

end
end SectionConjecture.LogBound.RankTests
