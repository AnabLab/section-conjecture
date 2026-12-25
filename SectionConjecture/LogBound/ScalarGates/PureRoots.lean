import SectionConjecture.LogBound.ScalarGates.PureVar

/-!
# Converging roots for pure steps

With no marked monomials (`[IsEmpty A]`) the arc gates of `ArcGates` have no sheets, and the
convergence of their roots at a tuple `z` is the absolute convergence of the centre and of its
inverse:

* `yRoot_mem_yAbsRing_pure`, `yRoot_inv_mem_yAbsRing_pure`: the moving root `(1+y)^{1/N}`
  and its inverse lie in `yAbsRing σ z` at every `z`, with no radius condition. They are the
  roots of the frame at the constant centre `1` (`arcRootsConverge_constUnit`).
* `arcRootsConverge_iff_absolute`: for `[IsEmpty A]`,
  `ArcRootsConverge σ z N ζ γ mon deg ↔ Absolute σ z γ ∧ Absolute σ z γ⁻¹`, at every place and
  for every unit `γ`, Laurent ends included. Forward by `ArcRootsConverge.absolute_root` and
  `ArcRootsConverge.absolute_root_inv`; back by `zAt_val`, `zAt_inv_val` and the two roots
  above.
* `arcRootsConverge_rampRoot`: the ramp root `X_a^{k/e_a}` satisfies it wherever `z_a ≠ 0`,
  at every place (no tameness, wildness or radius condition).

The offset of a pure step between the constant centre `1` (root offset `0`) and a series unit
whose root `ρ`, `ρ^N = u` (for instance `u = 1 + θ`, the centre `1 + θ − t`), has the offsets
`(±log ‖σ u‖ + 𝟙_{v|∞}) / N` of `bill_wMidRoot`:

* `arcGateCost_pure_le`: in both directions the arc gate with no marked monomials costs at
  most `pureMidCost v N D (log ‖σ u‖) = (2 + 20 D) w + (1 + 2 D) |log ‖σ u‖| +
  (3 + 2 log N + (9 + log 2) D) 𝟙_{v|∞}`, where `w = wild v N`: the frames cost nothing,
  the two powers of the moving root at most `|log ‖σ u‖| + 3 𝟙_{v|∞}`, each translation
  frame at most `w + 𝟙_{v|∞} log N`, and the gap at most `|log ‖σ u‖| + (1 + log 2) 𝟙_{v|∞}`.
* `abs_offset_root_sub`, `abs_offset_root_inv_sub`: the offsets of `ρ` and `ρ⁻¹` satisfy its
  hypothesis.
* `rate_pureMidCost`: these offsets are summable over the places, through the height of `u`.
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux ArcGates

variable {L : Type} [Fintype L] {N : ℕ} [NeZero N] {K : Type} [Field K] [CharZero K]
  {W : Type} [NormedField W] (σ : K →+* W) (z : L → W)

omit [Fintype L] [NeZero N] [CharZero K] in
theorem constUnit_one : constUnit L (1 : Kˣ) = 1 :=
  map_one _

omit [NeZero N] in
theorem zAt_one : zAt N (1 : (Puiseux L K)ˣ) = yRoot N := by
  rw [zAt, map_one, one_mul]

/-- The moving root `(1+y)^{1/N}` lies in `yAbsRing σ z` at every `z`: it is the root of the
frame at the constant centre `1`. -/
theorem yRoot_mem_yAbsRing_pure :
    ((yRoot N : (Puiseux (Option L) K)ˣ) : Puiseux (Option L) K) ∈ yAbsRing σ z := by
  have h := (arcRootsConverge_constUnit (A := PEmpty) (N := N) σ z (1 : K) (1 : Kˣ)
    (fun b => b.elim) (fun b => b.elim)).root
  rwa [constUnit_one, zAt_one] at h

/-- The inverse `(1+y)^{-1/N}` of the moving root lies in `yAbsRing σ z` at every `z`. -/
theorem yRoot_inv_mem_yAbsRing_pure :
    (↑(yRoot (L := L) (K := K) N)⁻¹ : Puiseux (Option L) K) ∈ yAbsRing σ z := by
  have h := (arcRootsConverge_constUnit (A := PEmpty) (N := N) σ z (1 : K) (1 : Kˣ)
    (fun b => b.elim) (fun b => b.elim)).root_inv
  rwa [constUnit_one, zAt_one] at h

/-- **Converging roots of a pure step.** With no marked monomials, the roots of the arc frame
at a unit `γ` converge at `z` exactly when `γ` and `γ⁻¹` converge absolutely at `z`. -/
theorem arcRootsConverge_iff_absolute {A : Type} [Fintype A] [DecidableEq A] [IsEmpty A]
    {ζ : K} {γ : (Puiseux L K)ˣ} {mon : A → Puiseux L K} {deg : A → ℕ} :
    ArcRootsConverge σ z N ζ γ mon deg ↔
      Absolute σ z (γ : Puiseux L K) ∧ Absolute σ z ((γ⁻¹ : (Puiseux L K)ˣ) : Puiseux L K) := by
  refine ⟨fun h => ⟨h.absolute_root, h.absolute_root_inv⟩, fun ⟨h, h'⟩ => ?_⟩
  exact
    { root := by
        rw [zAt_val]
        exact Subring.mul_mem _ (lift_mem_yAbsRing σ z h) (yRoot_mem_yAbsRing_pure σ z)
      root_inv := by
        rw [zAt_inv_val]
        exact Subring.mul_mem _ (lift_mem_yAbsRing σ z h') (yRoot_inv_mem_yAbsRing_pure σ z)
      sheet := fun s => isEmptyElim s.1
      sheet_inv := fun s => isEmptyElim s.1
      marked := fun b => isEmptyElim b }

/-- **The ramp root converges wherever `z_a ≠ 0`**, at every place: `X_a^{±k/e_a}` are
monomials in `a` alone. -/
theorem arcRootsConverge_rampRoot [DecidableEq L] {A : Type} [Fintype A] [DecidableEq A]
    [IsEmpty A] {ζ : K} {mon : A → Puiseux L K} {deg : A → ℕ} {a : L} (k : ℤ)
    (hza : z a ≠ 0) :
    ArcRootsConverge σ z N ζ (rampRoot a k) mon deg := by
  refine (arcRootsConverge_iff_absolute σ z).2 ⟨?_, ?_⟩
  · refine absolute_single 1 fun j hj => ?_
    by_cases hja : j = a
    · exact absurd (hja ▸ hj) hza
    · simp [Pi.single_eq_of_ne hja]
  · rw [rampRoot, monomial_inv]
    refine absolute_single 1 fun j hj => ?_
    by_cases hja : j = a
    · exact absurd (hja ▸ hj) hza
    · simp [Pi.single_eq_of_ne hja]

/-! ### The offset of a pure step to a series unit -/

section Cost

open Real Arith
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate rate_infinity rate_wild
  rate_abs_log)

/-- The common offset of the pure step between `1` and a series unit with `ρ^N = u`, and of
the step back, at the place `v`, with `l = log ‖σ u‖`. -/
def pureMidCost (v : Option Nat.Primes) (N D : ℕ) (l : ℝ) : ℝ :=
  (2 + 20 * D) * wild v N + (1 + 2 * D) * |l| + (3 + 2 * log N + (9 + log 2) * D) * infinity v

theorem pureMidCost_nonneg (v : Option Nat.Primes) (N D : ℕ) (l : ℝ) :
    0 ≤ pureMidCost v N D l := by
  have := wild_nonneg v N
  have := infinity_nonneg v
  have := log_natCast_nonneg N
  have := log_nonneg one_le_two
  unfold pureMidCost
  positivity

/-- The offset of `s - 1` exceeds that of `s` by at most `log 2` at infinity. -/
theorem gapCost_le (v : Option Nat.Primes) (x : ℝ) :
    gapCost v x ≤ max x 0 + log 2 * infinity v := by
  unfold gapCost
  split_ifs with hv
  · subst hv
    have h1 : exp x ≤ exp (max x 0) := exp_le_exp.2 (le_max_left _ _)
    have h2 : 1 ≤ exp (max x 0) := one_le_exp (le_max_right _ _)
    calc log (exp x + 1) ≤ log (2 * exp (max x 0)) :=
          log_le_log (by positivity) (by linarith)
      _ = max x 0 + log 2 * infinity none := by
          rw [log_mul two_ne_zero (exp_pos _).ne', log_exp, infinity_none]
          ring
  · have := mul_nonneg (log_nonneg one_le_two) (infinity_nonneg v)
    linarith

omit [NeZero N] in
theorem frameCost_pempty (v : Option Nat.Primes) (N : ℕ) [NeZero N] :
    frameCost v N PEmpty = 0 := by
  simp [frameCost, projCost]

/-- **The offset of a pure step to a series unit.** If the root offset `b` of one end
satisfies `|N b - 𝟙_{v|∞}| ≤ |l|` and the other end has root offset `0`, the arc gate with no
marked monomials costs at most `pureMidCost v N D l`, in both directions. -/
theorem arcGateCost_pure_le (v : Option Nat.Primes) (D : ℕ) {b l : ℝ}
    (hb : |N * b - infinity v| ≤ |l|) :
    arcGateCost v N PEmpty D (10 * wild v N) 0 b ≤ pureMidCost v N D l ∧
      arcGateCost v N PEmpty D (10 * wild v N) b 0 ≤ pureMidCost v N D l := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hI : 0 ≤ infinity v := infinity_nonneg v
  have hw : 0 ≤ wild v N := wild_nonneg v N
  have hl : 0 ≤ |l| := abs_nonneg l
  have hx : (N : ℝ) * b ≤ |l| + infinity v := by
    linarith [le_abs_self ((N : ℝ) * b - infinity v)]
  have hz0 : zCost v N 0 = infinity v := by
    rw [zCost, zero_add, max_eq_right (div_nonneg hI hN.le), mul_div_cancel₀ _ hN.ne']
  have hzb : zCost v N b ≤ |l| + 2 * infinity v := by
    rw [zCost, mul_max_of_nonneg _ _ hN.le, mul_zero, mul_add, mul_div_cancel₀ _ hN.ne']
    exact max_le (by positivity) (by linarith)
  have hT : transCost v N ≤ wild v N + infinity v * log N := by
    have hp : projCost v N Unit ≤ wild v N := by
      unfold projCost
      split
      · exact hw
      · simp
    unfold transCost
    linarith
  have hg : D * gapCost v (N * b) ≤ D * (|l| + infinity v + log 2 * infinity v) :=
    mul_le_mul_of_nonneg_left ((gapCost_le v _).trans
      (by linarith [max_le hx (by positivity : (0 : ℝ) ≤ |l| + infinity v)])) hD
  have hm : D * max ((N : ℝ) * b) 0 ≤ D * (|l| + infinity v) :=
    mul_le_mul_of_nonneg_left (max_le hx (by positivity)) hD
  refine ⟨?_, ?_⟩ <;>
  · simp only [arcGateCost, frameCost_pempty, add_zero, zero_add]
    unfold pureMidCost
    nlinarith

omit [CharZero K] in
/-- The root `ρ` of the series end, `ρ^N = u`, has offset `log ‖σ ρ‖ + 𝟙_{v|∞}/N`
(`bill_wMidRoot`), which satisfies the hypothesis of `arcGateCost_pure_le` with
`l = log ‖σ u‖`. -/
theorem abs_offset_root_sub {v : Option Nat.Primes} {σ : K →+* completedAt v} {ρ u : K}
    (hρu : ρ ^ N = u) :
    |N * (log ‖σ ρ‖ + infinity v / N) - infinity v| ≤ |log ‖σ u‖| := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [mul_add, mul_div_cancel₀ _ hN, add_sub_cancel_right, ← log_pow, ← norm_pow, ← map_pow,
    hρu]

omit [CharZero K] in
/-- The inverse root `ρ⁻¹` has offset `log ‖σ ρ⁻¹‖ + 𝟙_{v|∞}/N` (`bill_wMidRoot`), which
satisfies the hypothesis of `arcGateCost_pure_le` with `l = log ‖σ u‖`. -/
theorem abs_offset_root_inv_sub {v : Option Nat.Primes} {σ : K →+* completedAt v} {ρ u : K}
    (hρu : ρ ^ N = u) :
    |N * (log ‖σ ρ⁻¹‖ + infinity v / N) - infinity v| ≤ |log ‖σ u‖| := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [mul_add, mul_div_cancel₀ _ hN, add_sub_cancel_right, map_inv₀, norm_inv, log_inv,
    mul_neg, abs_neg, ← log_pow, ← norm_pow, ← map_pow, hρu]

/-- The offsets `pureMidCost` are summable over the places: `u` enters through its height. -/
theorem rate_pureMidCost (K : Type) [Field K] [NumberField K] (N D : ℕ) (u : K) :
    Rate K (fun v σ => pureMidCost v N D (log ‖σ u‖))
      ((2 + 20 * D) * (1 + log N) + (1 + 2 * D) * (2 * height u) +
        (3 + 2 * log N + (9 + log 2) * D) * 1) := by
  have h3 : 0 ≤ 3 + 2 * log N + (9 + log 2) * D := by
    have := log_natCast_nonneg N
    have := log_nonneg one_le_two
    positivity
  exact (((rate_wild K N).scale (by positivity)).add
    ((rate_abs_log u).scale (by positivity))).add ((rate_infinity K).scale h3)

end Cost

end

end SectionConjecture.LogBound.ScalarGates
