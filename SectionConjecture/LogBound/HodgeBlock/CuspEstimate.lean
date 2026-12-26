import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Estimates

/-!
# The cusp estimate for one period variation

Row T3 of the seed bridge (#2721, comment 8094357067). The packet `Availability.HodgeEstimate`
asks, in `HodgeEstimate.Good`, for a cusp estimate `CuspEstimate S c q K` of the boundary
variation `c := hV.boundaryVariation b` of the block.

openai/math proves cusp estimates only for families `m ↦ V m`, uniformly in `m`:
`UniformPeriod.cuspEstimate` needs `UniformPeriod G c`. This file applies it to the constant
family `m ↦ V`. For a constant family most fields of `UniformPeriod` hold for any `V`:
`ShiftPrices` and `VariationBounds` because a fixed value has a fixed height, and `Audited`
because the limiting period matrix is invertible. Two inputs remain, and `exists_cuspEstimate`
takes them as hypotheses:

* `G.Generates V.toArithmeticSystem` (row T2): the Betti monodromy along the loops of `G`
  generates the full matrix algebra. openai/math uses it in `UniformPeriod.cp_condition` to
  bound the condition number of the period matrix at the checkpoint `G.cp`.
* `Moderate`: polynomial growth of the period matrix `V.P` on semialgebraic placements.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.HodgeBlock

open OAI.AlgebraicGeometry.ZilberPink HodgeMetric Transport FlagGeneration.GrowthBounds
open OAI.NumberTheory.Transcendence.Groups (FI)
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
  {B : BoundaryPair E ι} {n : Type} [DecidableEq n] [Fintype n]

variable [Tangent.Current]

/-- The limiting period matrix of a boundary variation is invertible, so a single boundary
variation is `Audited` as a constant family. -/
lemma audited_const {b : NearbyMark B} {V : PeriodVariation B n} (c : BoundaryVariation b V) :
    Audited (n := fun _ => FI.of n) (V := fun _ => V) fun _ => c := by
  refine ⟨B.D.zero, ?_⟩
  by_cases hn : Nonempty n
  · have hpos : 0 < ‖(c.P B.D.zero).val‖ := norm_pos_iff.mpr (Units.ne_zero _)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖(c.P B.D.zero).val‖⁻¹ (one_lt_two : (1 : ℝ) < 2)
    refine ⟨.const k, fun _ _ => ?_⟩
    rw [GrowthTerm.eval]
    rw [inv_lt_iff_one_lt_mul₀ hpos] at hk
    linarith [mul_comm ‖(c.P B.D.zero).val‖ ((2 : ℝ) ^ k)]
  · exact ⟨.const 0, fun _ h => absurd h hn⟩

variable [Rules]

/-- (T3) **The cusp estimate for one period variation.** Let `V` be a good period variation
on the boundary pair `B`, `b` a nearby marking and `S` a window of the face. Suppose that the
Betti monodromy along the loops of `G` generates the full matrix algebra, and that the period
matrix has moderate growth on placements. Then for every allowance `q` the boundary variation
`hV.boundaryVariation b` has a cusp estimate `CuspEstimate S _ q K` for some `K`.

This is openai/math's `UniformPeriod.cuspEstimate` for the constant family `m ↦ V`. -/
theorem exists_cuspEstimate {V : PeriodVariation B n} (hV : V.Good) (b : NearbyMark B)
    {G : VariationBase B} (hG : G.Generates V.toArithmeticSystem)
    (hmod : Moderate (n := fun _ => FI.of n) fun _ => V)
    {S : Set B.D.Mark} (hS : Window S) (q : ℕ) :
    ∃ K, CuspEstimate S (hV.boundaryVariation b) q K := by
  have h : UniformPeriod (n := fun _ => FI.of n) (V := fun _ => V) G
      fun _ => hV.boundaryVariation b :=
    { good := fun _ => hV
      generates := fun _ => hG
      shift := fun _ _ _ => ⟨.fixed _, fun _ => .fixed⟩
      prices := ⟨.fixed (Fintype.card n, V.w, V.pairing.L, V.J, V.ω), fun _ => .fixed⟩
      upper := hmod
      audit := audited_const _ }
  obtain ⟨t, ht⟩ := h.cuspEstimate hS (.const q)
  exact ⟨t.eval 0, ht 0⟩

end SectionConjecture.LogBound.HodgeBlock
