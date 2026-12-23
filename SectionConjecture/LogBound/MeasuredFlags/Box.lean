import SectionConjecture.LogBound.MeasuredFlags.Finite

/-!
# Rational tests of the comparison targets

Section 23. Use ordinary rational conditions on the two components
of every reading. Passing to the limit never asks for a separate
realization for each entry.
-/

open Filter Topology

namespace SectionConjecture.LogBound.MeasuredFlags

open Flags

noncomputable section

variable {h d : ℕ}

/-- Rational centres for every reference of every request. -/
structure Box (h d : ℕ) where
  x : Request h d → Test → ℚ
  y : Request h d → Test → ℚ

namespace Box

variable (b : Box h d)

/-- Strict membership for a list of readings. -/
def inside (f : Request h d → Test → Reading) (r : ℚ) : Prop :=
  ∀ ν j, |(f ν j).anchorSq - b.x ν j| < r ∧ |(f ν j).rms - b.y ν j| < r

/-- Strict membership for a candidate at an ordinary integer. -/
def accepts (a : Targets h d) (r : ℚ) : Prop :=
  ∀ ν j, |a.anchor ν j - b.x ν j| < r ∧ |a.geometric ν j - b.y ν j| < r

private theorem approx (r : ℚ) (hr : 0 < r) (x : ℝ) :
    ∃ a : ℚ, |x - a| < r := by
  have h : 0 < (r : ℝ) := by exact_mod_cast hr
  obtain ⟨a, ha, hb⟩ := exists_rat_btwn (show x - r < x + r by linarith)
  exact ⟨a, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- A simultaneous rational box of arbitrarily small diameter. -/
theorem cover (f : Request h d → Test → Reading) {ε : ℝ} (he : 0 < ε) :
    ∃ (b : Box h d) (r : ℚ), 0 < r ∧ 2 * (r : ℝ) < ε ∧ b.inside f r := by
  obtain ⟨r, hr, he'⟩ := exists_rat_btwn (half_pos he)
  have h : 0 < r := by exact_mod_cast hr
  choose x hx using fun ν j => approx r h (f ν j).anchorSq
  choose y hy using fun ν j => approx r h (f ν j).rms
  exact ⟨⟨x, y⟩, r, h, by linarith, fun ν j => ⟨hx ν j, hy ν j⟩⟩

/-- A common box gives the requested accuracy. -/
theorem near {r : ℚ} {ε : ℝ} {f : Request h d → Test → Reading}
    {a : Targets h d} (hr : 2 * (r : ℝ) < ε) (hf : b.inside f r) (ha : b.accepts a r) :
    Near a f ε := by
  have h {x y z : ℝ} (hx : |x - z| < r) (hy : |y - z| < r) : |x - y| ≤ ε := by
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hx
    obtain ⟨h₃, h₄⟩ := abs_lt.mp hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact fun ν j => ⟨h (ha ν j).1 (hf ν j).1, h (ha ν j).2 (hf ν j).2⟩

end Box

end
end SectionConjecture.LogBound.MeasuredFlags
