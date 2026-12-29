import SectionConjecture.LogBound.MovingGates.RadialArc

/-!
# One moving-axis bound before measurement

Trchoice 42–88. At a fixed algebraic lift the route and the inverse
chart determine the price of both substitutions. The common substitution
has no radial term and is dominated by the same expression. There is
no assumption on the position of an archimedean observation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MovingGates.Radial

noncomputable section

open OAI.NumberTheory.Transcendence
open Arith PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Real
open VolumeComparison Puiseux MarkedCharts
open CompositeHeights (Airy)
open scoped Classical

variable (p : Nat.Primes) (c : ℕ) (I : Type) [Fintype I]

/-- One entry per seed and lift. The two coefficients multiply the
inverse and route height bounds with the height already factored out. -/
def wireCoeff (L U R : ℝ) : ℝ :=
  archRate p c L + geo (fun _ : I => 1) (fun _ => 1) + U + R + 4

variable {L : ℝ} (hL : 0 ≤ L)

include hL in
theorem wireCoeff_nonneg {U R : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R) :
    0 ≤ wireCoeff p c I L U R := by
  have hg : 0 ≤ geo (fun _ : I => 1) (fun _ => 1) := geo_nonneg _ (fun _ => one_pos)
  unfold wireCoeff archRate
  positivity

/-- The coefficient applies to the actual ink at truncation k². Use
the radial slope itself for the arc and zero for the common wire. -/
theorem wire_budget {A : Type} (w : Ink A) (C : Airy qbar) {U R H : ℝ}
    (hH : 1 ≤ H) (hU : 0 ≤ U) (hR : 0 ≤ R)
    (hw : Emb.Budget w.s.val (R * H)) (hi : Emb.Budget C.val (U * H))
    (k : ℕ) (hk : 0 < k) :
    let B := slope p c hL (k ^ 2)
    let A₀ := newRate I w C B (k ^ 2)
    Emb.Budget A₀.val (wireCoeff p c I L U R * (1 + log k) ^ 2 * H) ∧
      ∀ {J : Type} (s : Subst A J qbar) (T : Option Nat.Primes → Finset J)
        (b : Airy qbar), (∀ v, b v ≤ B v) →
        ∀ v, (s.after I w C b ⌊(k : ℝ) ^ 2⌋₊ T).s v ≤ A₀ v := by
  intro B A₀
  constructor
  · apply (newRate_square p c hL I w C hw hi k hk).mono
    have ha : 0 ≤ archRate p c L := by unfold archRate; positivity
    have hg : 0 ≤ geo (fun _ : I => 1) (fun _ => 1) := geo_nonneg _ (fun _ => one_pos)
    have hx : 1 ≤ (1 + log k) ^ 2 :=
      one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg k))
    let b := archRate p c L + geo (fun _ : I => 1) (fun _ => 1)
    have hb : 0 ≤ b := add_nonneg ha hg
    have hm := le_mul_of_one_le_right
      (mul_nonneg (add_nonneg (add_nonneg hb hU) hR) (zero_le_one.trans hH)) hx
    unfold wireCoeff
    dsimp [b] at hm hb
    linarith only [hm, le_mul_of_one_le_right hb hH,
      le_mul_of_one_le_right (zero_le_one.trans hx) hH]
  · intro J s T b h v
    rw [← Nat.cast_pow, Nat.floor_natCast]
    exact add_le_add (h v) le_rfl

end
end SectionConjecture.LogBound.MovingGates.Radial
