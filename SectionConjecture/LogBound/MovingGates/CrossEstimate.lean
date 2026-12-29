import SectionConjecture.LogBound.MovingGates.PairedKnot

/-!
# The relative matrix of two evaluations

Given the estimates for a bounded-depth recipe, bound the product
of the inverse first projection and the second projection. Multiplying
the difference by the inverse preserves its relative rank allowance.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.MovingGates.ArchTransfer

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights
open MatrixApprox Matrix Real
open scoped Matrix.Norms.L2Operator

/-- Exponent bound shared by both projections at depth l. -/
def costAt (H : ℝ) (l : ℕ) := (H + 1) * 2 ^ l

/-- Account for one inverse projection and all intermediate losses. -/
def accuracyAt (H : ℝ) (l : ℕ) (N : ℝ) :=
  N + costAt H l + l * (costAt H l + 1)

private lemma decay {D : ℝ} (hD : 1 ≤ D) (H N : ℝ) (l : ℕ) :
    costAt H l * D + (-accuracyAt H l N * D + l * (costAt H l * D + 1)) ≤ -N * D := by
  unfold accuracyAt
  linarith only [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) l)]

/-- Norm and low-rank approximation for the relative matrix. -/
theorem cross {l : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    {H D : ℝ} (hH : 0 ≤ H) (hD : 1 ≤ D)
    (ρ N : ℝ) (hρ : 0 < ρ)
    {U : GL X (ℂ × ℂ)} (u : Splice (pairedLeaves H D (ρ / 2^l) (accuracyAt H l N)) l U) :
    let M := U⁻¹.val.map (RingHom.fst ℂ ℂ) * U.val.map (RingHom.snd ℂ ℂ)
    ‖M‖ ≤ exp (2 * costAt H l * D) ∧
    ∃ A : Matrix X X ℂ, (A.rank : ℝ) ≤ ρ * Fintype.card X ∧ ‖M - 1 - A‖ ≤ exp (-N * D) := by
  let V := U⁻¹.val.map (RingHom.fst ℂ ℂ)
  let A := U.val.map (RingHom.fst ℂ ℂ)
  let B := U.val.map (RingHom.snd ℂ ℂ)
  have inv : V * A = 1 := by
    change (RingHom.fst ℂ ℂ).mapMatrix _ * (RingHom.fst ℂ ℂ).mapMatrix _ = _
    rw [← map_mul, Units.inv_mul, map_one]
  have hs : 0 ≤ ρ / 2^l := by positivity
  have hv : ‖V‖ ≤ exp (costAt H l * D) := (paired_knot hH hD hs u.2).1
  obtain ⟨_,hb,E,he,en⟩ := paired_knot hH hD hs u.1
  have prod : V * (B - A) = V * B - 1 := by rw [Matrix.mul_sub, inv]
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^l ≠ 0)] at he
  have low : RankErr ρ (V * B - 1) (V * E) := prod ▸ he.mul_left V
  refine ⟨?_, (V * B - 1) - V * E, low, ?_⟩
  · refine (norm_mul_le V B).trans ((mul_le_mul hv hb (norm_nonneg _) (exp_pos _).le).trans ?_)
    rw [← exp_add, mul_assoc 2, two_mul]
    exact le_refl (exp (costAt H l * D + costAt H l * D))
  · change ‖V * B - 1 - (V * B - 1 - V * E)‖ ≤ _
    rw [sub_sub_cancel]
    refine (norm_mul_le V E).trans ((mul_le_mul hv en (norm_nonneg _) (exp_pos _).le).trans ?_)
    rw [← exp_add]
    exact Real.exp_le_exp.mpr (decay hD H N l)

end SectionConjecture.LogBound.MovingGates.ArchTransfer
