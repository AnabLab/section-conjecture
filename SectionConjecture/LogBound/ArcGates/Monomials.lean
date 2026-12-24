import SectionConjecture.LogBound.ArcGates.Final
import SectionConjecture.LogBound.ScalarGates.RootSlope

/-!
# The per-degree cost of the marked monomials of the arc gates

trchoice §23.1 item 3 and Lemma 23.1 (`lem:cost4`, `fxgrid.tex` l.85–170): in the two final
arc gates the `w₀`-free part of a marked root is a monomial

  `arcMon i x b = (∏_j x_j^{b_j}) · X^i`

with algebraic constants `x_j` (roots of the digit base, of `c`, roots of unity), integer
exponents `b_j` (the digit exponent and the powers of `c`), and exponents `i ≥ 0` in the
Puiseux variables (in particular nonnegative powers of `t`). Its degree in the ramp variable `u`
is `rampDeg e u i = i_u / e_u`.

The rule of `fxgrid.tex` l.86–88 is: an algebraic factor `x^b` costs `(|b|/l) |log |x|_v|` per
unit ramp degree, and the sum over places uses twice the height. Here it reads:

* `norm_prod_zpow_le`: for a per-degree majorant `|b_j| ≤ r B_j` (one common `B_j` per
  constant, e.g. `B = ρ_dig` for the digit base), `‖σ (∏ x_j^{b_j})‖ ≤ exp (r · E)` with the
  envelope `E = digitEnvelope B x σ = ∑_j B_j |log ‖σ x_j‖|`, of rate `∑_j B_j · 2 ht(x_j)`
  (`rate_digitEnvelope`).
* `bill_arcMon`: the monomial has offset `r (E − h_u)`: its depth in `u` pays for its
  constant.
* `rampSlope v N d r₀ W E cb = |rootCost v N d| / r₀ + E + W · cb`: if every marked monomial has
  ramp degree `r ≥ r₀ > 0` and degree in `w₀` at most `W r`, and `cb` dominates the root offset
  of the centre plus `𝟙_{v|∞}/N`, then a slope `h_u ≥ rampSlope` in the ramp variable gives the
  input inequality `offset(mon m) + deg m · (offset(c) + 𝟙_{v|∞}/N) ≤ rootCost v N d` of the
  arc gate (`rootCost_ge_of_rampSlope`). The root cost is paid once (by the minimal ramp
  degree), the heights and the centres once per ramp degree, and nothing depends on the number
  of monomials.
* `rate_rampSlope`: the rate is `(2/N + 4d(1 + log N)/N)/r₀ + ∑_j B_j · 2 ht(x_j) + W R_c`,
  independent of the field, of `D` and of the number of monomials.
* `arcCentreBound N c₂ ρ`: a common `cb` for the three centres `2`, `1 + θ − t`, `1`, of rate
  `2 ht(c₂) + 2 ht(ρ) + 2/N`; the ramp slope of the arc gates then has the uniform rate of
  `rate_arcRampSlope`.
* At the chosen odd prime (`p ∤ N`, the `x_j`, `c₂`, `ρ` units) the ramp slope is zero
  (`arcRampSlope_eq_zero`): the high powers add no slope there.
* `stored_arcGateOne_of_ramp`, `stored_arcGateTwo_of_ramp`: `T₁` and `T₂` (and their inverses)
  are `FullRows.Stored` for every budget whose slope in the ramp variable is at least
  `rampSlope` and whose offsets dominate `arcGateCost`; the hypotheses `Hmon` and the endpoint
  inequalities of `stored_arcGateOne`, `stored_arcGateTwo` are derived from the exponent data.
* `stored_arcGates`: the two steps with two different codes (`pocode.tex` l.98–105: the code of
  the second step adds `B_f` on `I_f` to the code `A_{a₀}` of the first), sharing the middle
  root `midCentre e t N θ ρ`, the translation `T` and the mode register `Λ`.
-/

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate rate_infinity rate_abs_log
  rate_sum)
open ScalarGates
open Equiv (Perm)

set_option autoImplicit false

/-! ### The digit envelope -/

/-- `‖y^b‖ ≤ exp (|b| |log ‖y‖|)` in a normed field (also for `y = 0`). -/
theorem norm_zpow_le_exp {F : Type*} [NormedField F] (y : F) (b : ℤ) :
    ‖y ^ b‖ ≤ exp (|(b : ℝ)| * |log ‖y‖|) := by
  by_cases hy : y = 0
  · subst hy
    by_cases hb : b = 0
    · subst hb
      simp
    · rw [zero_zpow b hb, norm_zero]
      exact (exp_pos _).le
  · have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
    rw [norm_zpow, ← rpow_intCast, rpow_def_of_pos hy']
    refine exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul, mul_comm]

variable {J K : Type} [Fintype J] [Field K]

/-- The envelope `∑_j B_j |log ‖σ x_j‖|` of the constants of the marked monomials, for a
per-degree majorant `B` of their exponents. -/
def digitEnvelope (B : J → ℝ) (x : J → K) {v : Option Nat.Primes}
    (σ : K →+* completedAt v) : ℝ :=
  ∑ j, B j * |log ‖σ (x j)‖|

theorem digitEnvelope_nonneg {B : J → ℝ} (hB : 0 ≤ B) (x : J → K) {v : Option Nat.Primes}
    (σ : K →+* completedAt v) : 0 ≤ digitEnvelope B x σ :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hB j) (abs_nonneg _)

/-- The envelope vanishes where the constants are units. -/
theorem digitEnvelope_eq_zero (B : J → ℝ) {x : J → K} {v : Option Nat.Primes}
    {σ : K →+* completedAt v} (hx : ∀ j, ‖σ (x j)‖ = 1) : digitEnvelope B x σ = 0 := by
  simp [digitEnvelope, hx]

/-- **The per-degree estimate.** If `|b_j| ≤ r B_j` for every `j`, the constant
`∏_j x_j^{b_j}` has norm at most `exp (r · digitEnvelope B x σ)`. -/
theorem norm_prod_zpow_le {B : J → ℝ} (x : J → K) {b : J → ℤ} {r : ℝ}
    (hb : ∀ j, |(b j : ℝ)| ≤ r * B j) {v : Option Nat.Primes} (σ : K →+* completedAt v) :
    ‖σ (∏ j, x j ^ b j)‖ ≤ exp (r * digitEnvelope B x σ) := by
  rw [map_prod, norm_prod]
  calc ∏ j, ‖σ (x j ^ b j)‖ ≤ ∏ j, exp (r * B j * |log ‖σ (x j)‖|) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
        rw [map_zpow₀]
        exact (norm_zpow_le_exp _ _).trans
          (exp_le_exp.2 (mul_le_mul_of_nonneg_right (hb j) (abs_nonneg _)))
    _ = exp (r * digitEnvelope B x σ) := by
        rw [← exp_sum, digitEnvelope, Finset.mul_sum]
        simp only [mul_assoc]

/-- The envelope is summable over the places: its rate is `∑_j B_j · 2 ht(x_j)`. -/
theorem rate_digitEnvelope [NumberField K] {B : J → ℝ} (hB : 0 ≤ B) (x : J → K) :
    Rate K (fun _ σ => digitEnvelope B x σ) (∑ j, B j * (2 * height (x j))) := by
  simpa only [digitEnvelope] using
    rate_sum (s := Finset.univ) fun j _ => (rate_abs_log (x j)).scale (hB j)

/-! ### The marked monomials -/

variable {L : Type} [Fintype L]

/-- The `w₀`-free part `(∏_j x_j^{b_j}) · X^i` of a marked root. -/
def arcMon (i : L → ℤ) (x : J → K) (b : J → ℤ) : Puiseux L K :=
  HahnSeries.single i (∏ j, x j ^ b j)

/-- The degree `i_u / e_u` of the exponent `i` in the ramp variable `u`. -/
def rampDeg (e : L → ℕ+) (u : L) (i : L → ℤ) : ℝ :=
  (i u : ℝ) / ((e u : ℕ) : ℝ)

omit [Fintype J] [Field K] [Fintype L] in
theorem rampDeg_pos_iff (e : L → ℕ+) (u : L) (i : L → ℤ) : 0 < rampDeg e u i ↔ 0 < i u := by
  rw [rampDeg, div_pos_iff_of_pos_right (by positivity)]
  exact Int.cast_pos

omit [Fintype L] in
theorem based_arcMon {i : L → ℤ} (hi : 0 ≤ i) {u : L} (hu : 0 < i u) (x : J → K) (b : J → ℤ) :
    Based (arcMon i x b) := by
  intro j hj
  have hj' : j = i := by
    by_contra h
    exact hj (by simp [arcMon, h])
  subst hj'
  exact Pi.lt_def.2 ⟨hi, u, hu⟩

omit [Fintype L] in
/-- A monomial of positive ramp degree with nonnegative exponents is `Based`. -/
theorem based_arcMon_of_rampDeg {e : L → ℕ+} {u : L} {i : L → ℤ} (hi : 0 ≤ i) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr : r₀ ≤ rampDeg e u i) (x : J → K) (b : J → ℤ) : Based (arcMon i x b) :=
  based_arcMon hi ((rampDeg_pos_iff e u i).1 (hr₀.trans_le hr)) x b

omit [Fintype J] [Field K] in
/-- With nonnegative slopes and exponents, the depth is at least the part in `u`. -/
theorem mul_rampDeg_le_depth (e : L → ℕ+) {h : L → ℝ} (hh : 0 ≤ h) {i : L → ℤ} (hi : 0 ≤ i)
    (u : L) : h u * rampDeg e u i ≤ depth e h i := by
  have hterm : ∀ j, 0 ≤ h j / ((e j : ℕ) : ℝ) * (i j : ℝ) := fun j =>
    mul_nonneg (div_nonneg (hh j) (by positivity)) (by exact_mod_cast hi j)
  calc h u * rampDeg e u i = h u / ((e u : ℕ) : ℝ) * (i u : ℝ) := by
        rw [rampDeg]
        ring
    _ ≤ depth e h i :=
        Finset.single_le_sum (f := fun j => h j / ((e j : ℕ) : ℝ) * (i j : ℝ))
          (fun j _ => hterm j) (Finset.mem_univ u)

/-- **The bill of a marked monomial.** If `|b_j| ≤ r B_j` with `r = rampDeg e u i`, the
monomial has no pole and the offset `r (digitEnvelope B x σ − h_u)` at slopes `h ≥ 0`. -/
theorem bill_arcMon (e : L → ℕ+) {v : Option Nat.Primes} (σ : K →+* completedAt v)
    {h : L → ℝ} (hh : 0 ≤ h) {i : L → ℤ} (hi : 0 ≤ i) (u : L) {B : J → ℝ} (x : J → K)
    {b : J → ℤ} (hb : ∀ j, |(b j : ℝ)| ≤ rampDeg e u i * B j) :
    Bill e v σ h 0 (rampDeg e u i * (digitEnvelope B x σ - h u)) (arcMon i x b) := by
  refine bill_single (by rw [add_zero]; exact hi) ?_
  rw [add_zero]
  refine (norm_prod_zpow_le x hb σ).trans (exp_le_exp.2 ?_)
  have := mul_rampDeg_le_depth e hh hi u
  nlinarith

/-! ### The ramp slope -/

/-- The slope in the ramp variable that pays the marked roots at the place `v`: the root cost
once (divided by the minimal ramp degree `r₀`), the envelope `E` of the constants and `W` times
the centre majorant `cb` per ramp degree. -/
def rampSlope (v : Option Nat.Primes) (N d : ℕ) (r₀ W E cb : ℝ) : ℝ :=
  r₀⁻¹ * |rootCost v N d| + E + W * cb

theorem rampSlope_nonneg (v : Option Nat.Primes) (N d : ℕ) {r₀ W E cb : ℝ} (hr₀ : 0 ≤ r₀)
    (hW : 0 ≤ W) (hE : 0 ≤ E) (hcb : 0 ≤ cb) : 0 ≤ rampSlope v N d r₀ W E cb := by
  unfold rampSlope
  have := abs_nonneg (rootCost v N d)
  positivity

/-- **The input inequality of the arc gate.** A marked monomial of ramp degree `r ≥ r₀ > 0`,
degree `deg ≤ W r` in `w₀` and offset `r (E − h_u)` satisfies
`offset + deg · (bc + 𝟙_{v|∞}/N) ≤ rootCost v N d` whenever `bc + 𝟙_{v|∞}/N ≤ cb` and the slope
`h_u` is at least `rampSlope`. -/
theorem rootCost_ge_of_rampSlope {v : Option Nat.Primes} {N d : ℕ} {r r₀ W E cb bc hu : ℝ}
    {deg : ℕ} (hr₀ : 0 < r₀) (hr : r₀ ≤ r) (hdeg : (deg : ℝ) ≤ W * r)
    (hbc : bc + infinity v / N ≤ cb) (hcb : 0 ≤ cb) (hs : rampSlope v N d r₀ W E cb ≤ hu) :
    r * (E - hu) + deg * (bc + infinity v / N) ≤ rootCost v N d := by
  set R := |rootCost v N d|
  have hR : 0 ≤ R := abs_nonneg _
  have hr0 : 0 ≤ r := hr₀.le.trans hr
  have h1 : r * (E - hu) ≤ -(r * (r₀⁻¹ * R)) - r * (W * cb) := by
    have : E - hu ≤ -(r₀⁻¹ * R) - W * cb := by
      unfold rampSlope at hs
      linarith
    nlinarith
  have h2 : (deg : ℝ) * (bc + infinity v / N) ≤ r * (W * cb) := by
    calc (deg : ℝ) * (bc + infinity v / N) ≤ deg * cb :=
          mul_le_mul_of_nonneg_left hbc (Nat.cast_nonneg _)
      _ ≤ W * r * cb := mul_le_mul_of_nonneg_right hdeg hcb
      _ = r * (W * cb) := by ring
  have h3 : R ≤ r * (r₀⁻¹ * R) := by
    rw [← mul_assoc, ← div_eq_mul_inv]
    exact le_mul_of_one_le_left hR ((one_le_div hr₀).2 hr)
  have h4 : -R ≤ rootCost v N d := neg_abs_le _
  linarith

/-- At a finite place not dividing `N`, the ramp slope is zero once the envelope and the centre
majorant vanish. -/
theorem rampSlope_eq_zero {p : Nat.Primes} {N : ℕ} (hN : ¬ p.val ∣ N) (d : ℕ) (r₀ W : ℝ) :
    rampSlope (some p) N d r₀ W 0 0 = 0 := by
  have hw : wild (some p) N = 0 := LocalEstimates.Facet.wild_coprime hN
  simp [rampSlope, rootCost, hw]

/-- The rate of the ramp slope: one root cost per minimal ramp degree, the rate of the
envelope and `W` times the rate of the centre majorant. -/
theorem rate_rampSlope [NumberField K] (N d : ℕ) [NeZero N] {r₀ W : ℝ} (hr₀ : 0 < r₀)
    (hW : 0 ≤ W) {E cb : (v : Option Nat.Primes) → (K →+* completedAt v) → ℝ} {RE Rc : ℝ}
    (hE : Rate K E RE) (hc : Rate K cb Rc) :
    Rate K (fun v σ => rampSlope v N d r₀ W (E v σ) (cb v σ))
      (r₀⁻¹ * ((2 / N) * 1 + (4 * d / N) * (1 + log N)) + RE + W * Rc) :=
  (((rate_rootCost K N d).scale (inv_nonneg.2 hr₀.le)).add hE).add (hc.scale hW)

/-! ### The centres -/

/-- A common majorant of `offset(c) + 𝟙_{v|∞}/N` for the roots `c₂` (`c₂^N = 2`),
`ρ (1 − t/(1+θ))^{1/N}` and `1` of the three centres. -/
def arcCentreBound (N : ℕ) (c₂ ρ : K) (v : Option Nat.Primes) (σ : K →+* completedAt v) : ℝ :=
  |log ‖σ c₂‖| + |log ‖σ ρ‖| + 2 / N * infinity v

theorem arcCentreBound_nonneg (N : ℕ) (c₂ ρ : K) (v : Option Nat.Primes)
    (σ : K →+* completedAt v) : 0 ≤ arcCentreBound N c₂ ρ v σ := by
  unfold arcCentreBound
  have := infinity_nonneg v
  positivity

theorem arcCentreBound_two (N : ℕ) (c₂ ρ : K) (v : Option Nat.Primes)
    (σ : K →+* completedAt v) : log ‖σ c₂‖ + infinity v / N ≤ arcCentreBound N c₂ ρ v σ := by
  unfold arcCentreBound
  have := le_abs_self (log ‖σ c₂‖)
  have := abs_nonneg (log ‖σ ρ‖)
  have : 0 ≤ infinity v / N := div_nonneg (infinity_nonneg v) (Nat.cast_nonneg N)
  have : 2 / (N : ℝ) * infinity v = infinity v / N + infinity v / N := by ring
  linarith

theorem arcCentreBound_mid (N : ℕ) (c₂ ρ : K) (v : Option Nat.Primes)
    (σ : K →+* completedAt v) :
    log ‖σ ρ‖ + infinity v / N + infinity v / N ≤ arcCentreBound N c₂ ρ v σ := by
  unfold arcCentreBound
  have := le_abs_self (log ‖σ ρ‖)
  have := abs_nonneg (log ‖σ c₂‖)
  have : 2 / (N : ℝ) * infinity v = infinity v / N + infinity v / N := by ring
  linarith

theorem arcCentreBound_one (N : ℕ) (c₂ ρ : K) (v : Option Nat.Primes)
    (σ : K →+* completedAt v) : 0 + infinity v / N ≤ arcCentreBound N c₂ ρ v σ := by
  have := arcCentreBound_two N c₂ ρ v σ
  have := le_abs_self (log ‖σ c₂‖)
  unfold arcCentreBound at *
  have := abs_nonneg (log ‖σ c₂‖)
  have := abs_nonneg (log ‖σ ρ‖)
  have : 0 ≤ infinity v / N := div_nonneg (infinity_nonneg v) (Nat.cast_nonneg N)
  have : 2 / (N : ℝ) * infinity v = infinity v / N + infinity v / N := by ring
  linarith

/-- The centre majorant vanishes at a finite place where `c₂` and `ρ` are units. -/
theorem arcCentreBound_eq_zero (N : ℕ) {c₂ ρ : K} {p : Nat.Primes}
    {σ : K →+* completedAt (some p)} (h2 : ‖σ c₂‖ = 1) (hρ : ‖σ ρ‖ = 1) :
    arcCentreBound N c₂ ρ (some p) σ = 0 := by
  simp [arcCentreBound, h2, hρ, infinity]

/-- The rate of the centre majorant: `2 ht(c₂) + 2 ht(ρ) + 2/N`. -/
theorem rate_arcCentreBound [NumberField K] (N : ℕ) (c₂ ρ : K) :
    Rate K (fun v σ => arcCentreBound N c₂ ρ v σ)
      (2 * height c₂ + 2 * height ρ + 2 / N * 1) :=
  ((rate_abs_log c₂).add (rate_abs_log ρ)).add ((rate_infinity K).scale (by positivity))

/-- **The ramp slope of the arc gates has a uniform rate**:
`r₀⁻¹ (2/N + 4d(1 + log N)/N) + ∑_j B_j · 2 ht(x_j) + W (2 ht(c₂) + 2 ht(ρ) + 2/N)`,
independent of the field, of `D` and of the number of monomials. -/
theorem rate_arcRampSlope [NumberField K] (N d : ℕ) [NeZero N] {r₀ W : ℝ} (hr₀ : 0 < r₀)
    (hW : 0 ≤ W) {B : J → ℝ} (hB : 0 ≤ B) (x : J → K) (c₂ ρ : K) :
    Rate K (fun v σ => rampSlope v N d r₀ W (digitEnvelope B x σ) (arcCentreBound N c₂ ρ v σ))
      (r₀⁻¹ * ((2 / N) * 1 + (4 * d / N) * (1 + log N)) + ∑ j, B j * (2 * height (x j)) +
        W * (2 * height c₂ + 2 * height ρ + 2 / N * 1)) :=
  rate_rampSlope N d hr₀ hW (rate_digitEnvelope hB x) (rate_arcCentreBound N c₂ ρ)

/-- **Zero slope at the chosen prime**: if `p ∤ N` and the constants `x_j`, `c₂`, `ρ` are units
at `σ`, the ramp slope of the arc gates is zero there. -/
theorem arcRampSlope_eq_zero {p : Nat.Primes} {N : ℕ} (hN : ¬ p.val ∣ N) (d : ℕ) (r₀ W : ℝ)
    (B : J → ℝ) {x : J → K} {c₂ ρ : K} {σ : K →+* completedAt (some p)}
    (hx : ∀ j, ‖σ (x j)‖ = 1) (h2 : ‖σ c₂‖ = 1) (hρ : ‖σ ρ‖ = 1) :
    rampSlope (some p) N d r₀ W (digitEnvelope B x σ) (arcCentreBound N c₂ ρ (some p) σ) = 0 := by
  rw [digitEnvelope_eq_zero B hx, arcCentreBound_eq_zero N h2 hρ, rampSlope_eq_zero hN]

/-! ### The two final arc gates from the exponent data -/

section Stored

variable [CharZero K] [NumberField K] {N : ℕ} [NeZero N]
  {A Λ : Type} [Fintype A] [DecidableEq A] [Fintype Λ] [DecidableEq Λ]
  (φ : K →+* qbar) {e : L → ℕ+} (s : GrowthBudget K e) (D : ℕ) {ζ : K}
  (hζ : IsPrimitiveRoot ζ N)
  {P : (A × ZMod N → ZMod N) → Perm Λ} (hP : ∀ d d', P (d + d') = P d * P d')
  {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d') (d : ℕ)
  (hdiff : ∀ χ, projector ζ P χ ≠ 0 →
    ∀ a, Radicals.cyclicDifference^[d] (fun b => χ (a, b)) = 0)
  (u : L) {i : A → L → ℤ} (hi : ∀ a, 0 ≤ i a) (x : J → K) {b : A → J → ℤ} {B : J → ℝ}
  {deg : A → ℕ} {r₀ W : ℝ} (hr₀ : 0 < r₀) (hr : ∀ a, r₀ ≤ rampDeg e u (i a))
  (hb : ∀ a j, |(b a j : ℝ)| ≤ rampDeg e u (i a) * B j)
  (hdeg : ∀ a, (deg a : ℝ) ≤ W * rampDeg e u (i a))
  [DecidableEq L] {t : L} {θ ρ c₂ : K} (hρ : ρ ≠ 0) (h1 : 1 + θ ≠ 0) (hc₂ : c₂ ≠ 0)
  (ht : ∀ v σ, 10 * wild v N + log ‖σ (1 + θ)⁻¹‖ ≤ s.h v σ t)
  (hu : ∀ v (σ : K →+* completedAt v),
    rampSlope v N d r₀ W (digitEnvelope B x σ) (arcCentreBound N c₂ ρ v σ) ≤ s.h v σ u)
include hζ hdiff hi hr₀ hr hb hdeg h1 ht hu

/-- **`T₁` is stored, from the exponent data.** The gate from `w₀ = 2` to `w₀ = 1 + θ − t`
with marked monomials `arcMon (i a) x (b a)` (ramp degree at least `r₀`, constants with
per-degree majorant `B`, degree in `w₀` at most `W` per ramp degree) is `FullRows.Stored` for
every budget whose slope in the ramp variable `u` is at least `rampSlope` (with the envelope
`digitEnvelope B x σ` and the centre majorant `arcCentreBound N c₂ ρ`) and whose offsets
dominate `arcGateCost` for the gate and its inverse. -/
theorem stored_arcGateOne_of_ramp
    (hbo : ∀ v σ, arcGateCost v N A D (10 * wild v N) (log ‖σ c₂⁻¹‖)
      (log ‖σ ρ‖ + infinity v / N) ≤ s.b v σ)
    (hbo' : ∀ v σ, arcGateCost v N A D (10 * wild v N) (log ‖σ ρ⁻¹‖ + infinity v / N)
      (log ‖σ c₂‖) ≤ s.b v σ) :
    FullRows.Stored φ s (upU φ (arcGateUnit D hζ hP hT (fun a => arcMon (i a) x (b a)) deg
      (twoCentre c₂ hc₂) (midCentre e t N θ ρ hρ))) :=
  stored_arcGateOne φ s D hζ hP hT d hdiff
    (fun a => based_arcMon_of_rampDeg (hi a) hr₀ (hr a) x (b a))
    (fun v σ a => bill_arcMon e σ (s.h_nonneg v σ) (hi a) u x (hb a)) hρ h1 hc₂ ht
    (fun v σ a => rootCost_ge_of_rampSlope hr₀ (hr a) (hdeg a) (arcCentreBound_two N c₂ ρ v σ)
      (arcCentreBound_nonneg N c₂ ρ v σ) (hu v σ))
    (fun v σ a => rootCost_ge_of_rampSlope hr₀ (hr a) (hdeg a) (arcCentreBound_mid N c₂ ρ v σ)
      (arcCentreBound_nonneg N c₂ ρ v σ) (hu v σ)) hbo hbo'

/-- **`T₂` is stored, from the exponent data**: the gate from `w₀ = 1 + θ − t` to `w₀ = 1`,
under the same slope condition as `stored_arcGateOne_of_ramp`. -/
theorem stored_arcGateTwo_of_ramp
    (hbo : ∀ v σ, arcGateCost v N A D (10 * wild v N) (log ‖σ ρ⁻¹‖ + infinity v / N) 0 ≤
      s.b v σ)
    (hbo' : ∀ v σ, arcGateCost v N A D (10 * wild v N) 0 (log ‖σ ρ‖ + infinity v / N) ≤
      s.b v σ) :
    FullRows.Stored φ s (upU φ (arcGateUnit D hζ hP hT (fun a => arcMon (i a) x (b a)) deg
      (midCentre e t N θ ρ hρ) oneCentre)) :=
  stored_arcGateTwo φ s D hζ hP hT d hdiff
    (fun a => based_arcMon_of_rampDeg (hi a) hr₀ (hr a) x (b a))
    (fun v σ a => bill_arcMon e σ (s.h_nonneg v σ) (hi a) u x (hb a)) hρ h1 ht
    (fun v σ a => rootCost_ge_of_rampSlope hr₀ (hr a) (hdeg a) (arcCentreBound_one N c₂ ρ v σ)
      (arcCentreBound_nonneg N c₂ ρ v σ) (hu v σ))
    (fun v σ a => rootCost_ge_of_rampSlope hr₀ (hr a) (hdeg a) (arcCentreBound_mid N c₂ ρ v σ)
      (arcCentreBound_nonneg N c₂ ρ v σ) (hu v σ)) hbo hbo'

/-- **The two steps with two codes** (`pocode.tex` l.98–105). The first step `T₁` (from `2` to
`1 + θ − t`) uses the code `A` (multipliers `A_{a₀}` on `N_{a₀}`: frame `P`, monomials
`arcMon (i a) x (b a)`, degrees `deg`); the second step `T₂` (from `1 + θ − t` to `1`) retains
these and adds `B'` (multipliers `B_f` on `I_f`): frame `P₂` on `A ⊕ B'`, monomials and degrees
`Sum.elim`. Both steps use the same middle root `midCentre e t N θ ρ hρ`, the same translation
`T` on the same mode register `Λ`, and the same slope condition in the ramp variable. Both are
`FullRows.Stored`. Their product `T₂ T₁` is not one gate `T_{2→1}` of a single frame
(`arcGate_trans` needs one code): at the middle marking it contains the change of code
`Ψ₂ Φ₁`. -/
theorem stored_arcGates {B' : Type} [Fintype B'] [DecidableEq B']
    {P₂ : ((A ⊕ B') × ZMod N → ZMod N) → Perm Λ} (hP₂ : ∀ d d', P₂ (d + d') = P₂ d * P₂ d')
    (hdiff₂ : ∀ χ, projector ζ P₂ χ ≠ 0 →
      ∀ a, Radicals.cyclicDifference^[d] (fun b => χ (a, b)) = 0)
    {iB : B' → L → ℤ} (hiB : ∀ c, 0 ≤ iB c) {bB : B' → J → ℤ} {degB : B' → ℕ}
    (hrB : ∀ c, r₀ ≤ rampDeg e u (iB c))
    (hbB : ∀ c j, |(bB c j : ℝ)| ≤ rampDeg e u (iB c) * B j)
    (hdegB : ∀ c, (degB c : ℝ) ≤ W * rampDeg e u (iB c))
    (hbo₁ : ∀ v σ, arcGateCost v N A D (10 * wild v N) (log ‖σ c₂⁻¹‖)
      (log ‖σ ρ‖ + infinity v / N) ≤ s.b v σ)
    (hbo₁' : ∀ v σ, arcGateCost v N A D (10 * wild v N) (log ‖σ ρ⁻¹‖ + infinity v / N)
      (log ‖σ c₂‖) ≤ s.b v σ)
    (hbo₂ : ∀ v σ, arcGateCost v N (A ⊕ B') D (10 * wild v N)
      (log ‖σ ρ⁻¹‖ + infinity v / N) 0 ≤ s.b v σ)
    (hbo₂' : ∀ v σ, arcGateCost v N (A ⊕ B') D (10 * wild v N) 0
      (log ‖σ ρ‖ + infinity v / N) ≤ s.b v σ) :
    FullRows.Stored φ s (upU φ (arcGateUnit D hζ hP hT (fun a => arcMon (i a) x (b a)) deg
        (twoCentre c₂ hc₂) (midCentre e t N θ ρ hρ))) ∧
      FullRows.Stored φ s (upU φ (arcGateUnit D hζ hP₂ hT
        (fun a => arcMon (Sum.elim i iB a) x (Sum.elim b bB a)) (Sum.elim deg degB)
        (midCentre e t N θ ρ hρ) oneCentre)) :=
  ⟨stored_arcGateOne_of_ramp φ s D hζ hP hT d hdiff u hi x hr₀ hr hb hdeg hρ h1 hc₂ ht hu hbo₁
      hbo₁',
    stored_arcGateTwo_of_ramp φ s D hζ hP₂ hT d hdiff₂ u (Sum.forall.2 ⟨hi, hiB⟩) x hr₀
      (Sum.forall.2 ⟨hr, hrB⟩) (Sum.forall.2 ⟨hb, hbB⟩) (Sum.forall.2 ⟨hdeg, hdegB⟩) hρ h1 ht
      hu hbo₂ hbo₂'⟩

end Stored

end

end SectionConjecture.LogBound.ArcGates
