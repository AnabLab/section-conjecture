import SectionConjecture.LogBound.ScalarGates.Stored

/-!
# The root slopes of monomials with algebraic coefficients

In the common rows the stationary coordinates are algebraic constants. The marked root of a
monomial `m` at an endpoint `X_a` is then `c_m X_a^{l_m k / e_a}`, where
`c_m = ∏_{j ≠ i} x_j^{m_j}` is a product of chosen roots `x_j` of the stationary coordinates
and `l_m = m_i ≥ 1` the degree of `m` in the moving coordinate `i` (`monoEndpoint`; for a shape
this is `shapeEndpoint_const`).

`bill_monoEndpoint`: if `‖σ c_m‖ ≤ exp(l_m C)` for every monomial (an envelope `C ≥ 0` at
the place), the marked roots satisfy the hypothesis of `stored_shapeGate` for the slope

  `rootSlope = (e_a / k) (|rootCost v N d| + C)`

in the endpoint variable only. The depth `l_m (|rootCost| + C)` of the marked root pays its
whole bill, and each endpoint pays `rootCost` once, not once per monomial.

For a shape (`stored_constGate`) take a per-degree majorant `m_j ≤ m_i B_j` (`j ≠ i`) of the
active monomials. Then `C = ∑_{j ≠ i} B_j |log ‖σ x_j‖|` is an envelope (`norm_constCoef_le`).
Its rate is `∑_{j ≠ i} B_j · 2 ht(x_j)` (`rate_envelope`), and the slope has rate
`(e_a / k) (2/N + 4 d (1 + log N) / N + ∑_{j ≠ i} B_j · 2 ht(x_j))` (`rate_rootSlope`). That is
independent of the field, of `D` and of the number of monomials. It is the rule "an
algebraic factor `x^b` costs `(|b|/l) |log |x|_v|`" of manuscript/fxgrid.tex, with one common
majorant `B_j ≥ |b_j| / l` per coordinate slot.
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel FourierFrames Polylogarithm
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate rate_base rate_infinity
  rate_wild rate_abs_log rate_sum rate_zero)
open Equiv (Perm)
open scoped BigOperators

variable {L K A : Type} [Fintype L] [DecidableEq L] [Field K] [Fintype A]

/-- The endpoint at the variable `var` whose marked roots are `coef m · X_var^{deg m · k}`
(exponents in units of `1/e_var`). -/
def monoEndpoint (var : L) (k : ℤ) (coef : A → K) (deg : A → ℕ) : Endpoint L K A :=
  ⟨var, fun a => HahnSeries.single (Pi.single var ((deg a : ℤ) * k)) (coef a), k⟩

omit [Fintype A] in
theorem based_monoEndpoint {var : L} {k : ℤ} (hk : 0 < k) (coef : A → K) {deg : A → ℕ}
    (hdeg : ∀ a, 1 ≤ deg a) (a : A) : Based ((monoEndpoint var k coef deg).root a) := by
  intro i hi
  have hi' : i = Pi.single var ((deg a : ℤ) * k) := by
    by_contra h
    exact hi (by simp [monoEndpoint, h])
  subst hi'
  have : 0 < (deg a : ℤ) * k := mul_pos (by exact_mod_cast hdeg a) hk
  exact Pi.single_pos.2 this

/-- The root slope of the endpoint for an envelope `C` of the coefficients of its marked roots:
in the endpoint variable only. -/
def rootSlope (e : L → ℕ+) (var : L) (k : ℤ) (N d : ℕ) (v : Option Nat.Primes) (C : ℝ) :
    L → ℝ :=
  Pi.single var ((e var : ℝ) / k * (|rootCost v N d| + C))

omit [Fintype L] in
theorem rootSlope_nonneg (e : L → ℕ+) (var : L) {k : ℤ} (hk : 0 < k) (N d : ℕ)
    (v : Option Nat.Primes) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ rootSlope e var k N d v C :=
  Pi.single_nonneg.2 (mul_nonneg (div_nonneg (by positivity) (by exact_mod_cast hk.le))
    (by positivity))

omit [Fintype A] in
/-- The marked roots of the endpoint satisfy the hypothesis of `stored_shapeGate`, if `C` is an
envelope of their coefficients: `‖σ c_m‖ ≤ exp(l_m C)`. -/
theorem bill_monoEndpoint (e : L → ℕ+) {var : L} {k : ℤ} (hk : 0 < k) (coef : A → K)
    {deg : A → ℕ} (hdeg : ∀ a, 1 ≤ deg a) (N d : ℕ) {v : Option Nat.Primes}
    (σ : K →+* completedAt v) {C : ℝ} (hC : ∀ a, ‖σ (coef a)‖ ≤ exp (deg a * C)) {h : L → ℝ}
    (hh : rootSlope e var k N d v C ≤ h) (hh0 : 0 ≤ h) (a : A) :
    Bill e v σ h 0 (rootCost v N d) ((monoEndpoint var k coef deg).root a) := by
  have hdk : (0 : ℤ) < (deg a : ℤ) * k := mul_pos (by exact_mod_cast hdeg a) hk
  refine (bill_single (by rw [add_zero]; exact Pi.single_nonneg.2 hdk.le) ?_).mono hh hh0 le_rfl
    le_rfl
  rw [add_zero]
  have hdepth : depth e (rootSlope e var k N d v C) (Pi.single var ((deg a : ℤ) * k)) =
      (deg a : ℝ) * (|rootCost v N d| + C) := by
    rw [depth, Finset.sum_eq_single var]
    · simp only [rootSlope, Pi.single_eq_same, Int.cast_mul, Int.cast_natCast]
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      have he : ((e var : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    · intro j _ hj
      simp [rootSlope, Pi.single_eq_of_ne hj]
    · simp
  rw [hdepth]
  refine (hC a).trans (exp_le_exp.2 ?_)
  have h1 : (1 : ℝ) ≤ deg a := by exact_mod_cast hdeg a
  have h2 : |rootCost v N d| ≤ (deg a : ℝ) * |rootCost v N d| :=
    le_mul_of_one_le_left (abs_nonneg _) h1
  have h3 := neg_abs_le (rootCost v N d)
  nlinarith

omit [Fintype L] in
/-- `|rootCost|` is summable over the places, with a total independent of the field. -/
theorem rate_rootCost (K : Type) [Field K] [NumberField K] (N d : ℕ) [NeZero N] :
    Rate K (fun v _ => |rootCost v N d|) ((2 / N) * 1 + (4 * d / N) * (1 + log N)) :=
  (((rate_infinity K).scale (by positivity)).add ((rate_wild K N).scale (by positivity))).weaken
    (fun _ _ => abs_nonneg _) (fun v _ => by
      unfold rootCost infinity
      split
      · rw [abs_div, abs_neg, abs_two, Nat.abs_cast]
        have := wild_nonneg v N
        have : 0 ≤ 4 * (d : ℝ) / N := by positivity
        nlinarith
      · rw [abs_neg, abs_of_nonneg (by have := wild_nonneg v N; positivity)]
        ring_nf
        exact le_rfl)

omit [Fintype L] in
/-- The rates of the root slope, in each variable: one `rootCost` and the rate of the
envelope. -/
theorem rate_rootSlope [NumberField K] (e : L → ℕ+) (var : L) {k : ℤ} (hk : 0 < k)
    (N d : ℕ) [NeZero N] {C : (v : Option Nat.Primes) → (K →+* completedAt v) → ℝ} {R : ℝ}
    (hC : Rate K C R) (j : L) :
    Rate K (fun v σ => rootSlope e var k N d v (C v σ) j)
      (if j = var then (e var : ℝ) / k * ((2 / N) * 1 + (4 * d / N) * (1 + log N) + R)
        else 0) := by
  have hc : 0 ≤ (e var : ℝ) / k := div_nonneg (by positivity) (by exact_mod_cast hk.le)
  by_cases hj : j = var
  · subst hj
    simpa only [rootSlope, Pi.single_eq_same, ite_true] using
      ((rate_rootCost K N d).add hC).scale hc
  · simpa only [rootSlope, Pi.single_eq_of_ne hj, hj, ite_false] using rate_zero K

/-! ### Shapes with constant stationary coordinates -/

section Shape

variable {s : Shape} {c : s.Code}

open Classical in
/-- Marked roots of the coordinates of a shape: `X_var^{k/e_var}` for the moving coordinate
`i`, the constant `x j` (a chosen `N`-th root) for a stationary coordinate `j`. -/
def constRoots (i : s.Q) (var : L) (k : ℤ) (x : s.Q → K) : s.Q → Puiseux L K := fun j =>
  if j = i then HahnSeries.single (Pi.single var k) 1 else HahnSeries.C (x j)

/-- The coefficient `∏_{j ≠ i} x_j^{a_j}` of the marked root of the monomial `a`. -/
def constCoef {i : s.Q} (x : s.Q → K) (a : s.active c i) : K :=
  (a.val.erase i).prod fun j n => x j ^ n

omit [Fintype L] in
theorem active_ne_zero {i : s.Q} (a : s.active c i) : a.val i ≠ 0 :=
  (Finset.mem_filter.1 a.prop).2

/-- With constant stationary coordinates, the endpoint of a shape has the marked roots
`constCoef x m · X_var^{m_i k}`. -/
theorem shapeEndpoint_const (i : s.Q) (var : L) (k : ℤ) (x : s.Q → K) :
    shapeEndpoint (c := c) (i := i) var k (constRoots i var k x) =
      monoEndpoint var k (constCoef x) (fun a => a.val i) := by
  classical
  simp only [shapeEndpoint, monoEndpoint, Endpoint.mk.injEq, true_and, and_true]
  funext a
  have hi : i ∈ a.val.support := Finsupp.mem_support_iff.2 (active_ne_zero a)
  rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hi]
  have hrest : ∏ j ∈ a.val.support.erase i, constRoots i var k x j ^ a.val j =
      HahnSeries.C (constCoef x a) := by
    rw [constCoef, Finsupp.prod, Finsupp.support_erase, map_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [constRoots, ite_eq_right hji, Finsupp.erase_ne hji, map_pow]
  have hexp : (a.val i • Pi.single var k : L → ℤ) = Pi.single var ((a.val i : ℤ) * k) := by
    funext j
    by_cases hj : j = var
    · subst hj
      simp
    · simp [Pi.single_eq_of_ne hj]
  rw [hrest, constRoots, ite_eq_left rfl, HahnSeries.single_pow, one_pow, HahnSeries.C_apply,
    HahnSeries.single_mul_single, add_zero, one_mul, hexp]

omit [Fintype L] [DecidableEq L] [Fintype A] in
theorem le_exp_abs_log {r : ℝ} (hr : 0 ≤ r) : r ≤ exp |log r| := by
  rcases hr.eq_or_lt with h | h
  · rw [← h]
    exact (exp_pos _).le
  · calc r = exp (log r) := (exp_log h).symm
      _ ≤ exp |log r| := exp_le_exp.2 (le_abs_self _)

/-- The envelope `∑_{j ≠ i} B_j |log ‖σ x_j‖|` of the coefficients of the marked roots, for a
per-degree majorant `B` of the stationary exponents. -/
def envelope (i : s.Q) (B : s.Q → ℝ) (x : s.Q → K) {v : Option Nat.Primes}
    (σ : K →+* completedAt v) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, B j * |log ‖σ (x j)‖|

omit [Fintype L] [DecidableEq L] [Fintype A] in
theorem envelope_nonneg (i : s.Q) {B : s.Q → ℝ} (hB0 : 0 ≤ B) (x : s.Q → K)
    {v : Option Nat.Primes} (σ : K →+* completedAt v) : 0 ≤ envelope i B x σ :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hB0 j) (abs_nonneg _)

omit [Fintype L] [DecidableEq L] [Fintype A] in
/-- If `m_j ≤ m_i B_j` for `j ≠ i`, the envelope bounds the coefficient of the marked root of
`m` to the power `m_i`. -/
theorem norm_constCoef_le {i : s.Q} {B : s.Q → ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m : s.active c i, ∀ j ≠ i, (m.val j : ℝ) ≤ m.val i * B j) (x : s.Q → K)
    {v : Option Nat.Primes} (σ : K →+* completedAt v) (m : s.active c i) :
    ‖σ (constCoef x m)‖ ≤ exp ((m.val i : ℝ) * envelope i B x σ) := by
  rw [constCoef, Finsupp.prod, map_prod, norm_prod]
  calc ∏ j ∈ (m.val.erase i).support, ‖σ (x j ^ (m.val.erase i) j)‖
      ≤ ∏ j ∈ (m.val.erase i).support,
          exp (((m.val.erase i) j : ℝ) * |log ‖σ (x j)‖|) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
        rw [map_pow, norm_pow, exp_nat_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) (le_exp_abs_log (norm_nonneg _)) _
    _ = exp (∑ j ∈ (m.val.erase i).support, ((m.val.erase i) j : ℝ) * |log ‖σ (x j)‖|) :=
        (exp_sum ..).symm
    _ ≤ exp ((m.val i : ℝ) * envelope i B x σ) := by
        refine exp_le_exp.2 ?_
        rw [envelope, Finset.mul_sum]
        have hsub : (m.val.erase i).support ⊆ Finset.univ.erase i := by
          rw [Finsupp.support_erase]
          exact Finset.erase_subset_erase _ (Finset.subset_univ _)
        refine (Finset.sum_le_sum fun j hj => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => ?_)
        · have hji : j ≠ i := by
            rw [Finsupp.support_erase] at hj
            exact Finset.ne_of_mem_erase hj
          rw [Finsupp.erase_ne hji, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hB m j hji) (abs_nonneg _)
        · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hB0 j) (abs_nonneg _))

omit [Fintype L] [DecidableEq L] [Fintype A] in
/-- The envelope is summable over the places: its rate is `∑_{j ≠ i} B_j · 2 ht(x_j)`. -/
theorem rate_envelope [NumberField K] (i : s.Q) {B : s.Q → ℝ} (hB0 : 0 ≤ B) (x : s.Q → K) :
    Rate K (fun _ σ => envelope i B x σ)
      (∑ j ∈ Finset.univ.erase i, B j * (2 * height (x j))) := by
  simpa only [envelope] using
    rate_sum (s := Finset.univ.erase i) fun j _ => (rate_abs_log (x j)).scale (hB0 j)

/-- The root slopes of the two endpoints `a`, `b` with the same constant coordinates. -/
def constSlope (e : L → ℕ+) (a b : L) (k : ℤ) (i : s.Q) (B : s.Q → ℝ) (x : s.Q → K) (N : ℕ)
    (v : Option Nat.Primes) (σ : K →+* completedAt v) : L → ℝ :=
  rootSlope e a k N s.R v (envelope i B x σ) + rootSlope e b k N s.R v (envelope i B x σ)

omit [Fintype L] [Fintype A] in
theorem constSlope_nonneg (e : L → ℕ+) (a b : L) {k : ℤ} (hk : 0 < k) (i : s.Q)
    {B : s.Q → ℝ} (hB0 : 0 ≤ B) (x : s.Q → K) (N : ℕ) (v : Option Nat.Primes)
    (σ : K →+* completedAt v) : 0 ≤ constSlope e a b k i B x N v σ :=
  add_nonneg (rootSlope_nonneg e a hk N s.R v (envelope_nonneg i hB0 x σ))
    (rootSlope_nonneg e b hk N s.R v (envelope_nonneg i hB0 x σ))

omit [Fintype L] [Fintype A] in
theorem summable_constSlope [NumberField K] (e : L → ℕ+) (a b : L) {k : ℤ} (hk : 0 < k)
    (i : s.Q) {B : s.Q → ℝ} (hB0 : 0 ≤ B) (x : s.Q → K) (N : ℕ) [NeZero N] (j : L) :
    Summable fun v => 𝔼 σ, constSlope e a b k i B x N v σ j := by
  have := ((rate_rootSlope e a hk N s.R (rate_envelope i hB0 x) j).add
    (rate_rootSlope e b hk N s.R (rate_envelope i hB0 x) j)).summable
  simpa only [constSlope, Pi.add_apply] using this

/-- The budget of the gate of a shape with constant stationary coordinates. -/
def constBudget [NumberField K] (e : L → ℕ+) (D : ℕ) (a b : L) {k : ℤ} (hk : 0 < k)
    (i : s.Q) {B : s.Q → ℝ} (hB0 : 0 ≤ B) (x : s.Q → K) (N : ℕ) [NeZero N] :
    GrowthBudget K e :=
  rampBudget (N := N) K e (constSlope (s := s) e a b k i B x N)
    (constSlope_nonneg e a b hk i hB0 x N) (summable_constSlope e a b hk i hB0 x N)
    (s.active c i) D a b k k hk.le hk.le

omit [Fintype A] in
/-- **The total slope of `constBudget`**, summed over the variables and the places: the slope
`1` at infinity in the two endpoint variables, and one `rootCost` and the envelope per
endpoint. -/
theorem constBudget_slopes_le [NumberField K] (e : L → ℕ+) (D : ℕ) (a b : L) {k : ℤ}
    (hk : 0 < k) (i : s.Q) {B : s.Q → ℝ} (hB0 : 0 ≤ B) (x : s.Q → K) (N : ℕ) [NeZero N] :
    ∑ j, ∑' v, 𝔼 σ, (constBudget (c := c) e D a b hk i hB0 x N).h v σ j ≤
      2 + ((e a : ℝ) + e b) / k * ((2 / N) * 1 + (4 * s.R / N) * (1 + log N) +
        ∑ j ∈ Finset.univ.erase i, B j * (2 * height (x j))) := by
  refine (rampBudget_slopes_le (N := N) K e _ (constSlope_nonneg e a b hk i hB0 x N)
    (summable_constSlope e a b hk i hB0 x N) (s.active c i) D a b k k hk.le hk.le
    (R := fun j => (if j = a then (e a : ℝ) / k * ((2 / N) * 1 + (4 * s.R / N) * (1 + log N) +
        ∑ j ∈ Finset.univ.erase i, B j * (2 * height (x j))) else 0) +
      (if j = b then (e b : ℝ) / k * ((2 / N) * 1 + (4 * s.R / N) * (1 + log N) +
        ∑ j ∈ Finset.univ.erase i, B j * (2 * height (x j))) else 0))
    (fun j => ?_)).trans (le_of_eq ?_)
  · simpa only [constSlope, Pi.add_apply] using
      (rate_rootSlope e a hk N s.R (rate_envelope i hB0 x) j).add
        (rate_rootSlope e b hk N s.R (rate_envelope i hB0 x) j)
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

variable {N : ℕ} [NeZero N] {Y : Type} [Fintype Y] [DecidableEq Y]
  (play : GL s.Wire (ZMod N) →* Perm Y)

/-- **The gate of a shape with constant stationary coordinates is stored over every number
field containing the data.** Take a number field `K`, `φ : K →+* qbar`, a primitive `N`-th
root of unity `ζ`, chosen roots `x` of the stationary coordinates in `K`, and a per-degree
majorant `B ≥ 0` with `m_j ≤ m_i B_j` (`j ≠ i`) for the active monomials. Then the gate over
`qbar` between the endpoint variables `a ≠ b` is stored over `K` with the budget
`constBudget`:
* pole `N k + 2 D e` in `a` and in `b`;
* slopes `(e/k)(|rootCost| + ∑_{j ≠ i} B_j |log ‖σ x_j‖|) + infinity` in `a` and `b`, and `0`
  elsewhere;
* offsets `unitCost`. -/
theorem stored_constGate [NumberField K] (φ : K →+* qbar) (e : L → ℕ+) (D : ℕ) {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) {a b : L} (hab : a ≠ b) {k : ℤ} (hk : 0 < k) {i : s.Q}
    {B : s.Q → ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ m : s.active c i, ∀ j ≠ i, (m.val j : ℝ) ≤ m.val i * B j) (x : s.Q → K) :
    FullRows.Stored φ (constBudget (c := c) e D a b hk i hB0 x N)
      (shapeUnit play e D (hζ.map_of_injective φ.injective)
        ((shapeEndpoint (c := c) (i := i) a k (constRoots i a k x)).map φ)
        ((shapeEndpoint (c := c) (i := i) b k (constRoots i b k x)).map φ)) := by
  have hdeg : ∀ m : s.active c i, 1 ≤ m.val i := fun m =>
    Nat.one_le_iff_ne_zero.2 (active_ne_zero m)
  rw [shapeEndpoint_const, shapeEndpoint_const]
  refine stored_shapeGate play φ e D hζ _ (constSlope_nonneg e a b hk i hB0 x N)
    (summable_constSlope e a b hk i hB0 x N) (p := monoEndpoint a k (constCoef x) fun m => m.val i)
    (q := monoEndpoint b k (constCoef x) fun m => m.val i) hab
    (based_monoEndpoint hk _ hdeg) (based_monoEndpoint hk _ hdeg) (fun v σ m => ?_)
    (fun v σ m => ?_) hk.le hk.le
  · exact bill_monoEndpoint e hk _ hdeg N s.R σ (norm_constCoef_le hB0 hB x σ)
      (le_add_of_nonneg_right (rootSlope_nonneg e b hk N s.R v (envelope_nonneg i hB0 x σ)))
      (constSlope_nonneg e a b hk i hB0 x N v σ) m
  · exact bill_monoEndpoint e hk _ hdeg N s.R σ (norm_constCoef_le hB0 hB x σ)
      (le_add_of_nonneg_left (rootSlope_nonneg e a hk N s.R v (envelope_nonneg i hB0 x σ)))
      (constSlope_nonneg e a b hk i hB0 x N v σ) m

end Shape

end

end SectionConjecture.LogBound.ScalarGates
