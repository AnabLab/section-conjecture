import SectionConjecture.LogBound.Coding.TableCoefficientBounds
import SectionConjecture.LogBound.TorusExpansion.PlaybackBudget

/-!
# Uniform size bounds for both corrections of a realized table

Use the archimedean hypotheses of `SmallColumns.realize`. The radius
depends only on the fixed rule, order and growth rate. The bound on the
divided equation is simultaneous at all embeddings of the coding field.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.SmallColumns

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials MovingGates.Radial Arith PeriodBounds
open OAI.NumberTheory.RankCircuits.EC TorusExpansion

local notation "w∞" => World.inf (RingEquiv.refl ℂ)

variable {F : Type} [Field F] [NumberField F] {θ : F}

private theorem offset_bound (B : Band) (U D : ℝ) :
    ∀ᶠ k : ℝ in atTop, 1 ≤ k ^ (B.τ₁ / 2) ∧ U * k ^ (B.τ₁ / 2) + D ≤ k := by
  have h : 0 < B.τ₁ / 2 ∧ B.τ₁ / 2 < 1 := by
    unfold Band.τ₁ Band.lower Band.upper
    constructor <;> linarith [B.gamma.1, B.gamma.2]
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * D),
    eventually_mul_rpow_lt h.2 (2 * U)] with k hk hD cost
  rw [rpow_one] at cost
  exact ⟨one_le_rpow hk h.1.le, by linarith only [hD, cost]⟩

private theorem quotient_bound (R : ℕ) {r : ℝ} (hr : 0 < r) (θ : F) :
    ∀ᶠ k : ℝ in atTop, ∀ (e : F →ₐ[ℚ] ℂ) (v : ℝ), 0 < v → v < 1 →
      (1 / 2 * (v * r) + ‖e θ‖) ^ (2 * R - 1) ≤ exp k := by
  refine eventually_all.mpr fun e => ?_
  filter_upwards [tendsto_exp_atTop.eventually_ge_atTop ((r + ‖e θ‖) ^ (2 * R - 1))]
    with k hk v hv hv'
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) hk
  apply add_le_add _ (le_refl _)
  linarith only [hr, mul_lt_mul_of_pos_right hv' hr]

set_option maxHeartbeats 400000 in
/-- Choose one positive coefficient radius before the scale, the table
and its embedding. These bounds feed the error estimate at every order below R. -/
theorem eventually_realized_playback (B : Band) (R : ℕ) (τ : F →+* qbar)
    (hθ : θ ≠ 0) (U : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ k : ℝ in atTop,
      ∀ {K : Type} [Field K] {V : FI} {p : Nat.Primes} {h : ℕ} {ι : F →+* K}
        {q : Pair V p θ R} {b : Polynomials V q.β R} {T W : FI} {d : ℕ} {hR : 1 < R}
        {sel v : Fin h → V.α} {anchor : Fin h} {a m : ℕ} {c : ℝ}
        {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
        {x : V.α → PowerSeries F}
        (Y : Table ι q b T W d hR sel v anchor a B m c k E x) {A : ℝ},
        0 ≤ A → (a : ℝ) ^ R + R * (1 + A) ≤ U →
        (∀ i, Arch A L (PowerSeries.map τ (x i))) →
        (∀ j, ∃ g : MvPolynomial V.α F, MvPolynomial.map ι g = E j ∧
          Arch (U * k ^ (B.τ₁ / 2)) (L + 1)
            (PowerSeries.map τ (MvPolynomial.eval₂ PowerSeries.C x g))) →
        ∀ e : F →ₐ[ℚ] ℂ,
          ∃ M : ℝ, 0 < M ∧ M ≤ exp k ∧
            (∀ l, w∞.CoeffBound (fun _ : Unit => r)
              (PowerSeries.map e.toRingHom (arc (R := R) a x l)) M) ∧
            (∀ l, w∞.CoeffBound (fun _ : Unit => r)
              (PowerSeries.map e.toRingHom (Y.quotient l)) M) ∧
            let z := playbackShrink B k
            (1 / 2 * (z * r) + ‖e θ‖) ^ (2 * R - 1) ≤ exp k := by
  obtain ⟨H, hH, inv⟩ := inverse_height τ hθ
  let D := divisionCost R H
  let r := exp (-(L + 1 + D))
  have hr : 0 < r := exp_pos _
  have lim : Tendsto (playbackShrink B) atTop (nhds 0) := by
    have pos : 0 < B.lower := by unfold Band.lower Band.upper; linarith [B.gamma.1]
    exact tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_rpow_atTop (show 0 < 3 * B.lower / 4 by positivity))
  refine ⟨r, hr, ?_⟩
  filter_upwards [offset_bound B U D, quotient_bound R hr θ,
    lim.eventually (gt_mem_nhds one_pos)] with k bound price small
  intro K _ V p h ι q b T W d hR sel v anchor a m c E x Y A hA hU hx he e
  have hu : 0 ≤ U := (by positivity : (0 : ℝ) ≤ (a : ℝ) ^ R + R * (1 + A)).trans hU
  have cost := hU.trans (le_mul_of_one_le_right hu bound.1)
  obtain ⟨first, second⟩ := Y.playback_coefficients τ e hA hL hθ hH inv cost hx he
  exact ⟨_, exp_pos _, exp_le_exp.mpr bound.2, first, second, price e _ (exp_pos _) small⟩

end SectionConjecture.LogBound.Coding.SmallColumns
