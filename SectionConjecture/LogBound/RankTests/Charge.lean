import SectionConjecture.LogBound.RankTests.Jets

/-!
# Charging the jets against the uncut lengths

Lemma 17.1 (`lem:table`). The active and dormant tapes
use the same marker term. Only the active tape loses height to
the zero-output jet equations.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.RankTests

noncomputable section

open FlagInterpolation Module
open PadCalculus Availability Active
variable {D E : Type} [Fintype D] [Fintype E]
variable {R n m P : ℕ}

section
variable {K : Type} [Field K]

/-- Length with both sets of weights, before imposing the active
jet equations. -/
def gross (w : D → ℝ) (F G : Tape K D) (r η : ℝ) : ℝ :=
  2 * ∑ j, (r - w j) + 2 * (η * ht F + (1 - η) * ht G)

/-- Uncharged lengths add on a direct sum. -/
theorem gross_pair {F G : Tape K D} {F' G' : Tape K E}
    (w : D → ℝ) (v : E → ℝ) (r η : ℝ)
    (hF : Fits n F) (hG : Fits n G) (hF' : Fits m F') (hG' : Fits m G') :
    gross (Sum.elim w v) (pairTape F F') (pairTape G G') r η =
      gross w F G r η + gross v F' G' r η := by
  unfold gross
  rw [Fintype.sum_sum_type, ht_pair hF.finite hF'.finite,
    ht_pair hG.finite hG'.finite, Int.cast_add, Int.cast_add]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring
end

variable [M : World] [Arith M]
variable [DecidableEq D] {k : ★ ℝ} {X : Case D}
variable {F : Tape (★ ℂ) D}

/-- The numeric calculation at one entry, before averaging over
lifts, markings and windows. -/
theorem Jets.charge_eq (s : Jets F X.F R) (h : X.Costs k P) (hf : Fits n F)
    (w : D → ℝ) (r η : ℝ) :
    charge w X r η = gross w F X.G r η - 2 * η * s.total := by
  unfold charge gross
  rw [← s.loss hf h.active]
  ring

/-- If the jet image is only known to lie in a prescribed space,
a rank upper bound gives the desired lower length bound. -/
theorem Jets.charge_le (s : Jets F X.F R) (h : X.Costs k P) (hf : Fits n F)
    (w : D → ℝ) (r : ℝ) {η : ℝ} (hη : 0 ≤ η) {b z : ℝ}
    (hb : b ≤ gross w F X.G r η) (hz : s.total ≤ z) :
    b - 2 * η * z ≤ charge w X r η := by
  rw [s.charge_eq h hf]
  exact sub_le_sub hb (mul_le_mul_of_nonneg_left hz (by positivity))

end
end SectionConjecture.LogBound.RankTests
