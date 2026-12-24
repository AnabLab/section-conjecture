import SectionConjecture.LogBound.ScalarGates.Stored

/-!
# The root slopes of monomials with algebraic coefficients

In the common rows the stationary coordinates are algebraic constants. The marked root of a
monomial `m` at an endpoint `X_a` is then `c_m X_a^{l_m k / e_a}`, where `c_m` is a product
of chosen roots of the stationary coordinates and `l_m ≥ 1` the degree of `m` in the moving
coordinate (`monoEndpoint`; for a shape this is `shapeEndpoint_const`).

`bill_monoEndpoint`: the marked roots satisfy the hypothesis of `stored_shapeGate` for the
slope `rootSlope` in the endpoint variable only,

  `(e_a / k) ∑_m (|log ‖σ c_m‖| + |rootCost v N d|)`,

and these slopes have uniform rates (`rate_rootSlope`): at most
`(e_a / k) ∑_m (2 ht(c_m) + 2/N + 4 d (1 + log N) / N)`, independent of the field and of `D`.
This is the rule "an algebraic factor `x^b` costs `(|b|/l) |log |x|_v|`" of
manuscript/fxgrid.tex, with the sum over the monomials as the total.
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

/-- The root slope of the endpoint: in the endpoint variable only. -/
def rootSlope (e : L → ℕ+) (var : L) (k : ℤ) (coef : A → K) (N d : ℕ)
    (v : Option Nat.Primes) (σ : K →+* completedAt v) : L → ℝ :=
  Pi.single var ((e var : ℝ) / k * ∑ a, (|log ‖σ (coef a)‖| + |rootCost v N d|))

omit [Fintype L] in
theorem rootSlope_nonneg (e : L → ℕ+) (var : L) {k : ℤ} (hk : 0 < k) (coef : A → K)
    (N d : ℕ) (v : Option Nat.Primes) (σ : K →+* completedAt v) :
    0 ≤ rootSlope e var k coef N d v σ := by
  refine Pi.single_nonneg.2 (mul_nonneg (div_nonneg (by positivity) (by exact_mod_cast hk.le))
    (Finset.sum_nonneg fun a _ => by positivity))

/-- The marked roots of the endpoint satisfy the hypothesis of `stored_shapeGate`. -/
theorem bill_monoEndpoint (e : L → ℕ+) {var : L} {k : ℤ} (hk : 0 < k) (coef : A → K)
    {deg : A → ℕ} (hdeg : ∀ a, 1 ≤ deg a) (N d : ℕ) {v : Option Nat.Primes}
    (σ : K →+* completedAt v) {h : L → ℝ} (hh : rootSlope e var k coef N d v σ ≤ h)
    (hh0 : 0 ≤ h) (a : A) :
    Bill e v σ h 0 (rootCost v N d) ((monoEndpoint var k coef deg).root a) := by
  have hdk : (0 : ℤ) < (deg a : ℤ) * k := mul_pos (by exact_mod_cast hdeg a) hk
  refine (bill_single (by rw [add_zero]; exact Pi.single_nonneg.2 hdk.le) ?_).mono hh hh0 le_rfl
    le_rfl
  rw [add_zero]
  set T := ∑ a, (|log ‖σ (coef a)‖| + |rootCost v N d|)
  have hT : |log ‖σ (coef a)‖| + |rootCost v N d| ≤ T :=
    Finset.single_le_sum (f := fun a => |log ‖σ (coef a)‖| + |rootCost v N d|)
      (fun _ _ => by positivity) (Finset.mem_univ a)
  have hdepth : depth e (rootSlope e var k coef N d v σ) (Pi.single var ((deg a : ℤ) * k)) =
      (deg a : ℝ) * T := by
    rw [depth, Finset.sum_eq_single var]
    · simp only [rootSlope, Pi.single_eq_same, Int.cast_mul, Int.cast_natCast]
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      have he : ((e var : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      exact mul_comm _ _
    · intro j _ hj
      simp [rootSlope, Pi.single_eq_of_ne hj]
    · simp
  rw [hdepth]
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  have hdT : T ≤ (deg a : ℝ) * T := le_mul_of_one_le_left hT0 (by exact_mod_cast hdeg a)
  by_cases hc : coef a = 0
  · rw [hc, map_zero, norm_zero]
    exact (exp_pos _).le
  · have hpos : 0 < ‖σ (coef a)‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hc)
    rw [← exp_log hpos]
    refine exp_le_exp.2 ?_
    have h1 := le_abs_self (log ‖σ (coef a)‖)
    have h2 := neg_abs_le (rootCost v N d)
    linarith

omit [Fintype L] in
/-- The rates of the root slope, in each variable, are independent of the field and of `D`. -/
theorem rate_rootSlope [NumberField K] (e : L → ℕ+) (var : L) {k : ℤ} (hk : 0 < k)
    (coef : A → K) (N d : ℕ) [NeZero N] (j : L) :
    Rate K (fun v σ => rootSlope e var k coef N d v σ j)
      (if j = var then (e var : ℝ) / k * ∑ a : A, (2 * height (coef a) +
        ((2 / N) * 1 + (4 * d / N) * (1 + log N))) else 0) := by
  have hc : 0 ≤ (e var : ℝ) / k := div_nonneg (by positivity) (by exact_mod_cast hk.le)
  have hroot : Rate K (fun v _ => |rootCost v N d|) ((2 / N) * 1 + (4 * d / N) * (1 + log N)) :=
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
  have hsum := rate_sum (s := Finset.univ) (fun a _ => (rate_abs_log (coef a)).add hroot)
  by_cases hj : j = var
  · subst hj
    simpa only [rootSlope, Pi.single_eq_same, ite_true] using hsum.scale hc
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

/-- The root slopes of the two endpoints `a`, `b` with the same constant coordinates. -/
def constSlope (e : L → ℕ+) (a b : L) (k : ℤ) {i : s.Q} (x : s.Q → K) (N : ℕ)
    (v : Option Nat.Primes) (σ : K →+* completedAt v) : L → ℝ :=
  rootSlope e a k (constCoef (c := c) (i := i) x) N s.R v σ +
    rootSlope e b k (constCoef (c := c) (i := i) x) N s.R v σ

omit [Fintype L] in
theorem constSlope_nonneg (e : L → ℕ+) (a b : L) {k : ℤ} (hk : 0 < k) {i : s.Q}
    (x : s.Q → K) (N : ℕ) (v : Option Nat.Primes) (σ : K →+* completedAt v) :
    0 ≤ constSlope (c := c) e a b k (i := i) x N v σ :=
  add_nonneg (rootSlope_nonneg e a hk _ N s.R v σ) (rootSlope_nonneg e b hk _ N s.R v σ)

omit [Fintype L] in
theorem summable_constSlope [NumberField K] (e : L → ℕ+) (a b : L) {k : ℤ} (hk : 0 < k)
    {i : s.Q} (x : s.Q → K) (N : ℕ) [NeZero N] (j : L) :
    Summable fun v => 𝔼 σ, constSlope (c := c) e a b k (i := i) x N v σ j := by
  have := ((rate_rootSlope e a hk (constCoef (c := c) (i := i) x) N s.R j).add
    (rate_rootSlope e b hk (constCoef (c := c) (i := i) x) N s.R j)).summable
  simpa only [constSlope, Pi.add_apply] using this

/-- The budget of the gate of a shape with constant stationary coordinates. -/
def constBudget [NumberField K] (e : L → ℕ+) (D : ℕ) (a b : L) {k : ℤ} (hk : 0 < k)
    {i : s.Q} (x : s.Q → K) (N : ℕ) [NeZero N] : GrowthBudget K e :=
  rampBudget (N := N) K e (constSlope (c := c) e a b k (i := i) x N)
    (constSlope_nonneg e a b hk x N) (summable_constSlope e a b hk x N) (s.active c i) D a b k k
    hk.le hk.le

variable {N : ℕ} [NeZero N] {Y : Type} [Fintype Y] [DecidableEq Y]
  (play : GL s.Wire (ZMod N) →* Perm Y)

/-- **The gate of a shape with constant stationary coordinates is stored over every number
field containing the data.** For a number field `K`, `φ : K →+* qbar`, a primitive `N`-th root
of unity `ζ` and chosen roots `x` of the stationary coordinates in `K`, the gate over `qbar`
between the endpoint variables `a ≠ b` is stored over `K` with the budget `constBudget`:
pole `N k + 2 D e` in `a` and in `b`, slopes `constSlope + infinity` in `a` and `b` and
`0` elsewhere, offsets `unitCost`. -/
theorem stored_constGate [NumberField K] (φ : K →+* qbar) (e : L → ℕ+) (D : ℕ) {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) {a b : L} (hab : a ≠ b) {k : ℤ} (hk : 0 < k) {i : s.Q}
    (x : s.Q → K) :
    FullRows.Stored φ (constBudget (c := c) e D a b hk (i := i) x N)
      (shapeUnit play e D (hζ.map_of_injective φ.injective)
        ((shapeEndpoint (c := c) (i := i) a k (constRoots i a k x)).map φ)
        ((shapeEndpoint (c := c) (i := i) b k (constRoots i b k x)).map φ)) := by
  have hdeg : ∀ m : s.active c i, 1 ≤ m.val i := fun m =>
    Nat.one_le_iff_ne_zero.2 (active_ne_zero m)
  rw [shapeEndpoint_const, shapeEndpoint_const]
  refine stored_shapeGate play φ e D hζ _ (constSlope_nonneg e a b hk x N)
    (summable_constSlope e a b hk x N) (p := monoEndpoint a k (constCoef x) fun m => m.val i)
    (q := monoEndpoint b k (constCoef x) fun m => m.val i) hab
    (based_monoEndpoint hk _ hdeg) (based_monoEndpoint hk _ hdeg) (fun v σ m => ?_)
    (fun v σ m => ?_) hk.le hk.le
  · exact bill_monoEndpoint e hk _ hdeg N s.R σ
      (le_add_of_nonneg_right (rootSlope_nonneg e b hk _ N s.R v σ))
      (constSlope_nonneg e a b hk x N v σ) m
  · exact bill_monoEndpoint e hk _ hdeg N s.R σ
      (le_add_of_nonneg_left (rootSlope_nonneg e a hk _ N s.R v σ))
      (constSlope_nonneg e a b hk x N v σ) m

end Shape

end

end SectionConjecture.LogBound.ScalarGates
