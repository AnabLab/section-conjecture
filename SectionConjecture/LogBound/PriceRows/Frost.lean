import SectionConjecture.LogBound.PriceRows.Scores

/-!
# The receiver test built from the grid scores

`FrostTest` (`PriceRows/Receiver.lean`) needs, at one level `u` of a receiver, depths `W`
rounded from `S / weight` within the relative tolerance `1 / (2k)` (`Rounded`), receiver
coordinates `x` of radius exactly `rad e W`, and column scalars `w` scored at `p`.

* `roundDepth p S A k` rounds `S v / A` onto `ℚ · log p` within `(1 / (2k)) · (S v / A)`
  (`roundDepth_mem`, `rounded_roundDepth`). The depths of a suite are positive
  (`Suite.depth_pos`, from `TestBound.depth`), so the tolerance is positive.
* `depthPoint p e W v = padicRound p (-(W v / e v))` has radius exactly `rad e W v` whenever
  every `W v` lies in `ℚ · log p` (`norm_depthPoint`).
* `FrostTest.ofScores`: the receiver test with these depths and points, the column scalars
  `frostScalars p score (c.charge b u)` and `scored_frost` (cloud index `b ≥ 3`). The slots and
  winds are parameters.
-/

namespace SectionConjecture.LogBound.PriceRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Real
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection RowLaws Schanuel.Presentation
open Puiseux

attribute [local instance] Suite.field Suite.number Suite.finite Suite.rows Suite.cols
  Suite.inhabited Parameters.finite

variable (p : ℕ) [hp : Fact p.Prime]

/-! ### Depths on the grid `ℚ · log p` -/

/-- The depth `S v / A` rounded onto `ℚ · log p`, within the relative error `1 / (2k)`. -/
def roundDepth {J : Type} (S : J → ℝ) (A k : ℝ) (v : J) : ℝ :=
  roundShift p 1 ((1 / (2 * k)) * (S v / A)) (S v / A)

omit hp in
theorem roundDepth_mem {J : Type} (S : J → ℝ) (A k : ℝ) (v : J) :
    ∃ q : ℚ, roundDepth p S A k v = q * log p := by
  obtain ⟨q, hq⟩ := roundShift_mem p 1 ((1 / (2 * k)) * (S v / A)) (S v / A)
  exact ⟨q, by rw [roundDepth, hq, mul_one]⟩

/-- The rounded depths satisfy `Rounded` as soon as the depths and the weight are positive. -/
theorem rounded_roundDepth {J : Type} {S : J → ℝ} {A k : ℝ} (hS : ∀ v, 0 < S v)
    (hA : 0 < A) (hk : 0 < k) : Rounded S A k (roundDepth p S A k) := fun v => by
  have hv := hS v
  exact abs_roundShift_sub_le p one_pos (by positivity) _

/-! ### Receiver coordinates of exact radius -/

/-- Receiver coordinates of radius `rad e W`. -/
def depthPoint {J : Type} (e : J → ℕ+) (W : J → ℝ) (v : J) : ℂ_[p] :=
  padicRound p (-(W v / ((e v : ℕ) : ℝ)))

/-- The radius is exact on depths in `ℚ · log p`. -/
theorem norm_depthPoint {J : Type} (e : J → ℕ+) {W : J → ℝ}
    (hW : ∀ v, ∃ q : ℚ, W v = q * log p) (v : J) :
    ‖depthPoint p e W v‖ = rad e W v := by
  obtain ⟨q, hq⟩ := hW v
  have hm : ∃ r : ℚ, -(W v / ((e v : ℕ) : ℝ)) = r * log p :=
    ⟨-(q / ((e v : ℕ) : ℚ)), by rw [hq]; push_cast; ring⟩
  rw [depthPoint, norm_padicRound_of_mem p hm, rad]

/-! ### The receiver test -/

variable {k : ℝ} {hk : 2 ≤ k} {b j : ℕ}

omit hp in
/-- The depths of a suite are positive. -/
theorem Suite.depth_pos (a : Suite hk b j) (v : a.J) : 0 < a.S v :=
  (a.bounded ⟨0, a.pos⟩).depth v

variable [HasFullValueGroup] {a : Suite hk b j} {c : Parameters} {u : c.Λ} {pool : Fountain p}

/-- **The receiver test from the grid scores**, at every cloud index `b ≥ 3`. The depths are
`S / weight` rounded onto `ℚ · log p`, the receiver coordinates have exactly the radii of these
depths, and the column scalars are `frostScalars` at the temperature `c.charge b u`. -/
def FrostTest.ofScores (hb : 3 ≤ b) (one : 1 ≤ c.weight u) (slot : a.J ↪ ℕ)
    (wind : a.J → ℕ+) : FrostTest c a pool u where
  one := one
  slot := slot
  wind := wind
  W := roundDepth p a.S (c.weight u) k
  x := depthPoint p a.e (roundDepth p a.S (c.weight u) k)
  rounded := rounded_roundDepth p (Suite.depth_pos a) (by linarith) (by linarith)
  exactRad := norm_depthPoint p a.e (roundDepth_mem p a.S (c.weight u) k)
  w v := frostScalars p (a.T v).score (c.charge b u)
  scored := scored_frost p hb

/-- The depths of `FrostTest.ofScores` lie in `ℚ · log p`. -/
theorem FrostTest.ofScores_W_mem (hb : 3 ≤ b) (one : 1 ≤ c.weight u) (slot : a.J ↪ ℕ)
    (wind : a.J → ℕ+) (v : a.J) :
    ∃ q : ℚ, (FrostTest.ofScores p (pool := pool) hb one slot wind).W v = q * log p :=
  roundDepth_mem p a.S (c.weight u) k v

end
end SectionConjecture.LogBound.PriceRows
