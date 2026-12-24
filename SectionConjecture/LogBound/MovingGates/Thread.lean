import OAI.NumberTheory.Transcendence.Basic
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Transport
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Substitution
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Step

/-!
# Moving gates: the Taylor shift at a path vertex

The multi-variable version of openai/math's `CompositeHeights.LineVariation`: the Taylor shift
in the line variable at a path vertex, and the re-spelling of the vertex root through the arc
([M] path vertices; `trmark.tex` "Choice of paths").

The Puiseux variables are indexed by a finite type `J` with one distinguished root variable
`j₀`, which plays the role of openai/math's vertical variable `false`. All other variables play
the role of the horizontal variable `true`: they are kept fixed, and their exponents are
untouched. At a vertex with root order `r` the root orders are `rootOrder j₀ r` (`r` at `j₀`, one
elsewhere), and `pinJ j₀ r k` is the exponent of `z^k`, where `z = z_r^r` is the line variable.
* `twitch`: the formal Taylor shift `z ↦ z + t`, with its price `bill_twitch`.
* `Thread`: a re-spelling of the vertex root `z_r` as the route's root `z_e` through the arc `u`,
  `z_r^r = u(z_e^e)`. `Thread.stroke` is the Taylor shift followed by the re-spelling, a power
  series in `t`, with its price `Thread.rate`. `thread_exists` constructs a thread.
* `Thread.exists_slide`: through a thread, a formal sheet at the vertex becomes a formal sheet at
  the endpoint with a Taylor slide (openai/math's `raw_reed`, for an arbitrary ring map).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MovingGates

noncomputable section

open OAI.NumberTheory.Transcendence
open VolumeComparison Puiseux HahnSeries Arith Real
open scoped PowerSeries

variable {J : Type} [DecidableEq J]

/-! ## Root orders and exponents -/

/-- The root orders at a path vertex: `r` at the root variable `j₀`, one elsewhere. -/
def rootOrder (j₀ : J) (r : ℕ+) : J → ℕ+ := Function.update (fun _ => 1) j₀ r

/-- The exponent of `z^k` in the root `z_r = z^{1/r}`: `r k` at `j₀`, zero elsewhere. -/
def pinJ (j₀ : J) (r : ℕ+) (k : ℕ) : J → ℤ := Pi.single j₀ ((r : ℤ) * k)

section Pins

variable (j₀ : J) (r : ℕ+)

/-- The root order at the root variable is `r`. -/
@[simp] lemma rootOrder_self : rootOrder j₀ r j₀ = r := Function.update_self ..

/-- The root order at a fixed variable is one. -/
lemma rootOrder_of_ne {j : J} (h : j ≠ j₀) : rootOrder j₀ r j = 1 :=
  Function.update_of_ne h ..

/-- At the root variable, `z^k` has exponent `r k`. -/
@[simp] lemma pinJ_self (k : ℕ) : pinJ j₀ r k j₀ = (r : ℤ) * k := Pi.single_eq_same ..

/-- At a fixed variable, `z^k` has exponent zero. -/
lemma pinJ_of_ne {j : J} (h : j ≠ j₀) (k : ℕ) : pinJ j₀ r k j = 0 := Pi.single_eq_of_ne h _

/-- `z^0` has exponent zero. -/
@[simp] lemma pinJ_zero : pinJ j₀ r 0 = 0 := by simp [pinJ]

/-- The exponent of a product of powers of `z` is the sum. -/
lemma pinJ_add (k l : ℕ) : pinJ j₀ r (k + l) = pinJ j₀ r k + pinJ j₀ r l := by
  simp [pinJ, mul_add, Pi.single_add]

/-- The exponent of `z^k` is `k` times that of `z`. -/
lemma pinJ_eq_smul (k : ℕ) : pinJ j₀ r k = k • pinJ j₀ r 1 := by
  ext j
  by_cases h : j = j₀
  · subst h; simp [mul_comm]
  · simp [pinJ_of_ne _ _ h]

/-- The exponents of the powers of `z` are nonnegative. -/
lemma pinJ_nonneg (k : ℕ) : 0 ≤ pinJ j₀ r k := by simp [pinJ]

variable [Fintype J]

/-- The depth over the root orders, split at the root variable. -/
lemma depth_rootOrder (h : J → ℝ) (i : J → ℤ) :
    depth (rootOrder j₀ r) h i =
      depth (rootOrder j₀ r) (Function.update h j₀ 0) i + h j₀ * ((i j₀ : ℝ) / (r : ℕ)) := by
  unfold depth
  have hs : ∑ j ∈ Finset.univ.erase j₀,
        Function.update h j₀ 0 j / ((rootOrder j₀ r j : ℕ) : ℝ) * (i j : ℝ) =
      ∑ j ∈ Finset.univ.erase j₀, h j / ((rootOrder j₀ r j : ℕ) : ℝ) * (i j : ℝ) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hs]
  simp only [Function.update_self, rootOrder_self, zero_div, zero_mul, zero_add]
  ring

/-- The depth of `z^k` is `k` times the slope at the root variable. -/
@[simp] lemma depth_pinJ (h : J → ℝ) (k : ℕ) :
    depth (rootOrder j₀ r) h (pinJ j₀ r k) = h j₀ * k := by
  have z : depth (rootOrder j₀ r) (Function.update h j₀ 0) (pinJ j₀ r k) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      by_cases hj : j = j₀
      · subst hj; simp
      · simp [pinJ_of_ne _ _ hj]
  rw [depth_rootOrder, z, zero_add, pinJ_self]
  push_cast
  rw [mul_div_cancel_left₀ _ (by positivity : ((r : ℕ) : ℝ) ≠ 0)]

end Pins

/-! ## The Taylor shift in the line variable -/

section Twitch

variable {K : Type} [Field K] [CharZero K] (j₀ : J)

/-- The formal Taylor shift `z ↦ z + t` in the line variable `z = z_r^r`: the slide of the root
variable `j₀`, rescaled from a relative to an absolute displacement. -/
def twitch (r : ℕ+) : Puiseux J K →+* PowerSeries (Puiseux J K) :=
  (PowerSeries.rescale (single (-pinJ j₀ r 1) 1)).comp (slide r j₀).toRingHom

variable (r : ℕ+) (f : Puiseux J K)

/-- The coefficients of the Taylor shift: those of the slide, divided by `z^k`. -/
lemma twitch_coeff (k : ℕ) :
    PowerSeries.coeff k (twitch j₀ r f) =
      single (-pinJ j₀ r k) 1 * PowerSeries.coeff k (slide r j₀ f) := by
  simp [twitch, single_pow, pinJ_eq_smul j₀ r k]

/-- The constant term of the Taylor shift is the series itself. -/
@[simp] lemma constantCoeff_twitch : PowerSeries.constantCoeff (twitch j₀ r f) = f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, twitch_coeff]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma rescale_c {R : Type} [CommRing R] (a x : R) :
    PowerSeries.rescale a (PowerSeries.C x) = PowerSeries.C x := by
  simpa only [zero_mul, PowerSeries.rescale_zero_apply,
    PowerSeries.constantCoeff_C] using PowerSeries.rescale_rescale (PowerSeries.C x) 0 a

/-- The Taylor shift fixes the series without the root variable. -/
lemma twitch_stationary (h : ∀ i ∈ f.support, i j₀ = 0) :
    twitch j₀ r f = PowerSeries.C f := by
  simp [twitch, slide_stationary _ _ h, rescale_c]

/-- The Taylor shift sends the line variable `z` to `z + t`. -/
lemma twitch_w : twitch j₀ r (single (pinJ j₀ r 1) 1 : Puiseux J K) =
    PowerSeries.C (single (pinJ j₀ r 1) 1) + PowerSeries.X := by
  have hm : (single (pinJ j₀ r 1) 1 : Puiseux J K) * single (-pinJ j₀ r 1) 1 = 1 := by
    simp [single_mul_single]
  have hc : slide r j₀ (single (pinJ j₀ r 1) 1 : Puiseux J K) =
      PowerSeries.C (single (pinJ j₀ r 1) 1) * (1 + PowerSeries.X) := by
    rw [slide_single,
      show ((pinJ j₀ r 1 j₀ : ℤ) : ℚ) / ((r : ℕ) : ℚ) = ((1 : ℕ) : ℚ) by simp,
      PowerSeries.binomialSeries_nat, pow_one]
  simp [twitch, hc, rescale_c, mul_add, ← mul_assoc]
  rw [← map_mul, hm, map_one, one_mul]

/-- At root order one, the Taylor shift keeps the exponents of `j₀` nonnegative. -/
lemma twitch_ordinary (h : ∀ i ∈ f.support, 0 ≤ i j₀) (k : ℕ) :
    ∀ i ∈ (PowerSeries.coeff k (twitch j₀ 1 f)).support, 0 ≤ i j₀ := by
  intro i hi
  change _ ≠ 0 at hi
  rw [twitch_coeff, coeff_single_mul, sub_neg_eq_add, one_mul, coeff_coeff_slide] at hi
  have hp := h _ (right_ne_zero_of_mul hi)
  simp only [Pi.add_apply, pinJ_self, PNat.one_coe, Nat.cast_one, one_mul, div_one] at hi hp
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hp
  by_contra! hf
  rw [hn, Int.cast_natCast, Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt (by omega)] at hi
  simp at hi

variable [Fintype J]

/-- The price of the Taylor coefficients of the shift, with constant slopes. -/
lemma bill_twitch {v : Option Nat.Primes} {σ : K →+* completedAt v} {a b : ℝ} {p : ℕ}
    (H : Bill (rootOrder j₀ r) v σ (fun _ => a) (pinJ j₀ r p) b f)
    (hw : wild v r ≤ a) (k : ℕ) :
    Bill (rootOrder j₀ r) v σ (fun _ => 2 * a) (pinJ j₀ r (k + p)) (b + a * p + 2 * a * k)
      (PowerSeries.coeff k (twitch j₀ r f)) := by
  have ai := (infinity_le_wild ..).trans hw
  have a0 := (infinity_nonneg _).trans ai
  rw [twitch_coeff, pinJ_add, ← zero_add (b + _ + _)]
  refine (bill_single ?_ ?_).mul ((H.slide j₀ k (by rw [rootOrder_self])
    (fun _ => by dsimp; linarith) (by linarith)).mono_b ?_)
  · simp
  · simp
  · have r0 : 0 < ((r : ℕ) : ℝ) := by positivity
    simp only [pinJ_self, Int.cast_mul, Int.cast_natCast,
      abs_of_nonneg (mul_nonneg r0.le (Nat.cast_nonneg p)),
      mul_div_assoc (infinity v), mul_div_cancel_left₀ _ r0.ne']
    gcongr

end Twitch

/-! ## Threads -/

variable {K : Type} [Field K] {v : Option Nat.Primes} {σ : K →+* completedAt v}

/-- The arc `u(z)` in the line variable `z = z_e^e`. -/
def curveJ (j₀ : J) (e : ℕ+) : Polynomial K →+* Puiseux J K :=
  Polynomial.eval₂RingHom C (single (pinJ j₀ e 1) 1)

omit [DecidableEq J] in
/-- No negative powers of the root variable `j₀`, unless at a cusp. -/
def Regular (cusp : Prop) (j₀ : J) (f : Puiseux J K) : Prop :=
  ¬ cusp → ∀ i ∈ f.support, 0 ≤ i j₀

variable [Fintype J]

/-- A re-spelling of the vertex root `z_r` as the route's root `z_e` through the arc `u`:
`z_r^r = u(z_e^e)`. -/
structure Thread (r e : ℕ+) (j₀ : J) (cusp : Prop) (u : Polynomial K) where
  /-- Away from a cusp the vertex root is the line variable. -/
  smooth : ¬ cusp → r = 1
  /-- The substitution. -/
  op : Puiseux J K →+ Puiseux J K
  /-- The substitution is multiplicative on regular series. -/
  mul {f g : Puiseux J K} : Regular cusp j₀ f → Regular cusp j₀ g → op (f * g) = op f * op g
  /-- The substitution fixes the series without the root variable. -/
  stationary {f : Puiseux J K} : (∀ i ∈ f.support, i j₀ = 0) → op f = f
  /-- The substitution sends `z_r^r` to `u(z_e^e)`. -/
  variable_w : op (single (pinJ j₀ r 1) 1) = curveJ j₀ e u
  /-- For the zero arc, regular series go to series without the root variable. -/
  freezes {f : Puiseux J K} : Regular cusp j₀ f → u = 0 → ∀ i ∈ (op f).support, i j₀ = 0
  /-- The price of the substitution. -/
  paid {v : Option Nat.Primes} {σ : K →+* completedAt v} {a b : ℝ} {p : ℕ} {f : Puiseux J K} :
    wild v e ≤ a → (∀ n, ‖σ (u.coeff n)‖ ≤ exp (a * n)) → Regular cusp j₀ f →
    Bill (rootOrder j₀ r) v σ (fun _ => 2 * a) (pinJ j₀ r p) b f →
    Bill (rootOrder j₀ e) v σ (fun _ => 20 * a) (pinJ j₀ e p) (b + 2 * a * p) (op f)

namespace Thread

variable [CharZero K] {r e : ℕ+} {j₀ : J} {cusp : Prop} {u : Polynomial K}
    (P : Thread r e j₀ cusp u) {f g : Puiseux J K}

/-- The Taylor shift followed by the re-spelling: a power series in the displacement `t`. -/
def stroke (f : Puiseux J K) : PowerSeries (Puiseux J K) :=
  PowerSeries.mk fun k => P.op (PowerSeries.coeff k (twitch j₀ r f))

/-- The coefficients of a stroke. -/
lemma stroke_coeff (f : Puiseux J K) (k : ℕ) :
    PowerSeries.coeff k (P.stroke f) =
      P.op (PowerSeries.coeff k (twitch j₀ r f)) := PowerSeries.coeff_mk ..

/-- The constant term of a stroke is the re-spelled series. -/
lemma constantCoeff_stroke (f : Puiseux J K) :
    PowerSeries.constantCoeff (P.stroke f) = P.op f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, P.stroke_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_twitch]

/-- A stroke fixes the series without the root variable. -/
lemma stroke_stationary (hf : ∀ i ∈ f.support, i j₀ = 0) :
    P.stroke f = PowerSeries.C f := by
  ext k : 1
  rw [P.stroke_coeff, twitch_stationary _ _ _ hf, PowerSeries.coeff_C, apply_ite P.op,
    P.stationary hf, map_zero]

omit [CharZero K] in
/-- The substitution fixes one. -/
lemma op_one : P.op 1 = 1 := by
  classical
  apply P.stationary
  intro i hi
  by_cases h : i = 0
  · subst i; rfl
  · simp [h] at hi

/-- The stroke of the line variable `z_r^r` is `u(z_e^e) + t`. -/
lemma stroke_w :
    P.stroke (single (pinJ j₀ r 1) 1) = PowerSeries.C (curveJ j₀ e u) + PowerSeries.X := by
  ext k : 1
  simp [P.stroke_coeff, twitch_w, PowerSeries.coeff_C, PowerSeries.coeff_X,
    apply_ite P.op, P.variable_w, P.op_one]

include P in
/-- The Taylor coefficients of a regular series are regular. -/
lemma regular_twitch (hf : Regular cusp j₀ f) (k : ℕ) :
    Regular cusp j₀ (PowerSeries.coeff k (twitch j₀ r f)) := by
  intro nc
  rw [P.smooth nc]
  exact twitch_ordinary j₀ f (hf nc) k

/-- Strokes are multiplicative on regular series. -/
lemma stroke_mul (hf : Regular cusp j₀ f) (hg : Regular cusp j₀ g) :
    P.stroke (f * g) = P.stroke f * P.stroke g := by
  ext k : 1
  simp only [PowerSeries.coeff_mul, P.stroke_coeff, map_mul, map_sum,
    P.mul (P.regular_twitch hf _) (P.regular_twitch hg _)]

/-- Strokes are additive. -/
lemma stroke_add (f g : Puiseux J K) :
    P.stroke (f + g) = P.stroke f + P.stroke g := by
  ext k : 1
  simp [P.stroke_coeff]

/-- The stroke of zero is zero. -/
lemma stroke_zero : P.stroke 0 = 0 := by ext k : 1; simp [P.stroke_coeff]

/-- The stroke of one is one. -/
lemma stroke_one : P.stroke 1 = 1 := by
  ext k : 1
  simp [P.stroke_coeff, PowerSeries.coeff_one, apply_ite P.op, P.op_one]

/-- The price of the Taylor coefficients of a stroke, with slope `s` on the fixed variables and
`z` on the root variable. -/
lemma rate {a b s z : ℝ} {p : ℕ} (hf : Regular cusp j₀ f)
    (H : Bill (rootOrder j₀ r) v σ (fun _ => a) (pinJ j₀ r p) b f)
    (hr : wild v r ≤ a) (he : wild v e ≤ a)
    (hu : ∀ n, ‖σ (u.coeff n)‖ ≤ exp (a * n)) (k : ℕ)
    (hs : 20 * a ≤ s) (hz : 0 ≤ z) (hz' : 20 * a ≤ z ∨ u = 0) :
    Bill (rootOrder j₀ e) v σ (Function.update (fun _ => s) j₀ z) (pinJ j₀ e (k + p))
      (b + 25 * a * p + 25 * a * k) (PowerSeries.coeff k (P.stroke f)) := by
  rw [stroke_coeff]
  have ha := (wild_nonneg ..).trans he
  have B := P.paid he hu (P.regular_twitch hf k) (bill_twitch j₀ r f H hr k)
  refine B.discount fun i hi => ⟨B.support i hi, ?_⟩
  have hx := B.support i hi
  have hle : Function.update (fun _ => 20 * a) j₀ 0 ≤ Function.update (fun _ : J => s) j₀ 0 := by
    intro j
    by_cases hj : j = j₀
    · subst hj; simp
    · simp only [Function.update_of_ne hj]; exact hs
  have R := depth_mono_left (rootOrder j₀ e) hle hx
  rw [depth_rootOrder j₀ e (fun _ => 20 * a), depth_rootOrder j₀ e (Function.update _ j₀ z),
    Function.update_idem, Function.update_self]
  have pos : 0 ≤ (((i + pinJ j₀ e (k + p)) j₀ : ℤ) : ℝ) / ((e : ℕ) : ℝ) :=
    div_nonneg (Int.cast_nonneg (hx j₀)) (Nat.cast_nonneg _)
  have kp := mul_nonneg ha (Nat.cast_nonneg k)
  have pp := mul_nonneg ha (Nat.cast_nonneg p)
  rw [Nat.cast_add]
  rcases hz' with hp | hp
  · linarith only [kp, pp, R, mul_le_mul_of_nonneg_right hp pos]
  · have eq : (((i + pinJ j₀ e (k + p)) j₀ : ℤ) : ℝ) / ((e : ℕ) : ℝ) = (k : ℝ) + p := by
      simp [P.freezes (P.regular_twitch hf k) hp i hi, mul_div_cancel_left₀ _ (show
        ((e : ℕ) : ℝ) ≠ 0 by positivity)]
    rw [eq]
    linarith only [kp, pp, R,
      mul_nonneg hz (add_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg p))]

end Thread

/-! ## Existence of threads -/

/-- Instructions for a thread: substitute the root variable times a factor. Negative powers
need factors only at a cusp. -/
structure Factors (r e : ℕ+) (j₀ : J) (cusp : Prop) (u : Polynomial K) where
  /-- The ratio of the root orders. -/
  d : ℕ+
  /-- The vertex root order times the ratio is the route's root order. -/
  prod : e.val = d.val * r.val
  /-- Away from a cusp the vertex root is the line variable. -/
  smooth : (¬ cusp) → r = 1
  /-- The factors. -/
  F : ℤ → Puiseux J K
  /-- The factors have nonnegative exponents. -/
  bot (n : ℤ) : Aground (F n)
  /-- The zeroth factor is one. -/
  unit : F 0 = 1
  /-- The factors are multiplicative, for nonnegative indices away from a cusp. -/
  sum {m n : ℤ} : (¬ cusp → 0 ≤ m ∧ 0 ≤ n) → F (m + n) = F m * F n
  /-- The line variable times the `r`-th factor is the arc. -/
  line : single (pinJ j₀ e 1) 1 * F r.val = curveJ j₀ e u
  /-- For the zero arc, the factors of nonzero index vanish. -/
  flat (n : ℤ) : u = 0 → n ≠ 0 → F n = 0
  /-- The price of the factors. -/
  price {v : Option Nat.Primes} {σ : K →+* completedAt v} {a : ℝ} :
    wild v e ≤ a → (∀ n, ‖σ (u.coeff n)‖ ≤ exp (a * n)) → ∀ n : ℤ,
    Bill (rootOrder j₀ e) v σ (fun _ => 20 * a) 0 (2 * a * (|(n : ℝ)| / r.val)) (F n)

omit [Fintype J] in
private def stretchAt (j₀ : J) (d : ℕ+) : (J → ℤ) →+ (J → ℤ) where
  toFun i := Function.update i j₀ (d.val * i j₀)
  map_zero' := by
    ext j
    by_cases hj : j = j₀
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  map_add' i k := by
    ext j
    by_cases hj : j = j₀
    · subst hj; simp [mul_add]
    · simp [Function.update_of_ne hj]

omit [Fintype J] in
private lemma stretchAt_self (j₀ : J) (d : ℕ+) (i : J → ℤ) :
    stretchAt j₀ d i j₀ = d.val * i j₀ := by
  simp [stretchAt]

omit [Fintype J] in
private lemma stretchAt_of_ne (j₀ : J) (d : ℕ+) (i : J → ℤ) {j : J} (hj : j ≠ j₀) :
    stretchAt j₀ d i j = i j := by
  simp [stretchAt, Function.update_of_ne hj]

namespace Factors

variable {r e : ℕ+} {j₀ : J} {cusp : Prop} {u : Polynomial K} (X : Factors r e j₀ cusp u)

private def load : Load J K where
  stretch := stretchAt j₀ X.d
  reflects i k := by
    constructor
    · intro h j
      have hj' := h j
      by_cases hj : j = j₀
      · subst hj
        rw [stretchAt_self, stretchAt_self] at hj'
        exact le_of_mul_le_mul_left hj' (by positivity)
      · rwa [stretchAt_of_ne _ _ _ hj, stretchAt_of_ne _ _ _ hj] at hj'
    · intro h j
      by_cases hj : j = j₀
      · subst hj
        rw [stretchAt_self, stretchAt_self]
        exact mul_le_mul_of_nonneg_left (h _) (by positivity)
      · rw [stretchAt_of_ne _ _ _ hj, stretchAt_of_ne _ _ _ hj]
        exact h j
  v i := X.F (i j₀)
  v_zero := X.unit
  aground _ := X.bot _

private lemma load_stretch : X.load.stretch = stretchAt j₀ X.d := rfl

private lemma stretch_peg : X.load.stretch (pinJ j₀ r 1) = pinJ j₀ e 1 := by
  rw [load_stretch]
  ext j
  by_cases hj : j = j₀
  · subst hj
    rw [stretchAt_self, pinJ_self, pinJ_self, X.prod]
    push_cast
    ring
  · rw [stretchAt_of_ne _ _ _ hj, pinJ_of_ne _ _ hj, pinJ_of_ne _ _ hj]

private lemma stretch_pin (p : ℕ) :
    X.load.stretch (pinJ j₀ r p) = pinJ j₀ e p := by
  rw [pinJ_eq_smul j₀ r p, map_nsmul, X.stretch_peg, ← pinJ_eq_smul]

private lemma depth_stretch (h : J → ℝ) (i : J → ℤ) :
    depth (rootOrder j₀ e) h (X.load.stretch i) = depth (rootOrder j₀ r) h i := by
  rw [load_stretch]
  unfold depth
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = j₀
  · subst hj
    rw [stretchAt_self, rootOrder_self, rootOrder_self, X.prod]
    have d0 : ((X.d : ℕ) : ℝ) ≠ 0 := by positivity
    have r0 : ((r : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  · rw [stretchAt_of_ne _ _ _ hj, rootOrder_of_ne _ _ hj, rootOrder_of_ne _ _ hj]

private lemma cost_gap {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (p : ℕ) (i : J → ℤ)
    (hi : 0 ≤ i + pinJ j₀ r p) :
    2 * a * (|(i j₀ : ℝ)| / r.val) ≤
      ((b + 2 * a * p) - b) + depth (rootOrder j₀ e) (fun _ => 20 * a)
        (X.load.stretch i + X.load.stretch (pinJ j₀ r p)) -
      depth (rootOrder j₀ r) (fun _ => 2 * a) (i + pinJ j₀ r p) := by
  rw [← map_add, depth_stretch, depth_rootOrder j₀ r (fun _ => 20 * a),
    depth_rootOrder j₀ r (fun _ => 2 * a)]
  have r0 : 0 < (r.val : ℝ) := by positivity
  have hs : 0 ≤ (((i + pinJ j₀ r p) j₀ : ℤ) : ℝ) := Int.cast_nonneg (hi j₀)
  have hp := div_nonneg hs r0.le
  have lt : |(i j₀ : ℝ)| / r.val ≤ (((i + pinJ j₀ r p) j₀ : ℤ) : ℝ) / r.val + p := by
    simp only [Pi.add_apply, pinJ_self, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_div,
      mul_div_cancel_left₀ _ r0.ne'] at hp ⊢
    rw [← abs_of_pos r0, ← abs_div, abs_of_pos r0]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hle :
      Function.update (fun _ => 2 * a) j₀ 0 ≤ Function.update (fun _ : J => 20 * a) j₀ 0 := by
    intro j
    by_cases hj : j = j₀
    · subst hj; simp
    · simp only [Function.update_of_ne hj]; linarith
  have R := depth_mono_left (rootOrder j₀ r) hle hi
  linarith only [mul_le_mul_of_nonneg_left lt ha, mul_nonneg ha hp, R]

/-- The thread of a set of instructions. -/
def thread : Thread r e j₀ cusp u where
  smooth := X.smooth
  op := ⟨⟨X.load.run, X.load.run_zero⟩, X.load.run_add⟩
  mul hf hg := X.load.run_mul (fun i hi j hj =>
    X.sum fun nc => ⟨hf nc i hi, hg nc j hj⟩)
  stationary hf := X.load.fixed fun i hi => by
    constructor
    · rw [load_stretch]
      ext j
      by_cases hj : j = j₀
      · subst hj; rw [stretchAt_self, hf i hi, mul_zero]
      · rw [stretchAt_of_ne _ _ _ hj]
    · change X.F (i j₀) = 1
      rw [hf i hi, X.unit]
  variable_w := by
    change X.load.run _ = _
    rw [X.load.run_single, stretch_peg]
    change single (pinJ j₀ e 1) 1 * X.F (pinJ j₀ r 1 j₀) = _
    rw [pinJ_self, Nat.cast_one, mul_one]
    exact X.line
  freezes _ hu j hj := by
    classical
    obtain ⟨i, -, k, hk, rfl⟩ := X.load.support_run hj
    change k ∈ (X.F (i j₀)).support at hk
    by_cases hi : i j₀ = 0
    · rw [hi, X.unit] at hk
      have : k = 0 := by
        by_contra h
        simp [h] at hk
      rw [this, add_zero, load_stretch, stretchAt_self, hi, mul_zero]
    · rw [X.flat _ hu hi] at hk
      simp at hk
  paid he hu _ H := by
    rw [← X.stretch_pin]
    exact X.load.bill H fun i hi => (X.price he hu _).mono_b
      (X.cost_gap ((wild_nonneg ..).trans he) _ _ _ (H.support i hi))

end Factors

open Polynomial (divX)

variable (j₀ : J) (e : ℕ+)

omit [Fintype J] in
/-- The arc `X` is the line variable. -/
@[simp] lemma curveJ_X : curveJ j₀ e (Polynomial.X : Polynomial K) = single (pinJ j₀ e 1) 1 := by
  simp [curveJ]

omit [Fintype J] in
/-- A constant arc is a constant. -/
@[simp] lemma curveJ_C (x : K) : curveJ j₀ e (Polynomial.C x) = C x := by simp [curveJ]

omit [Fintype J] in
/-- The line variable has positive exponents. -/
lemma based_wJ : Based (single (pinJ j₀ e 1) 1 : Puiseux J K) :=
  based_single (by simp [pinJ])

/-- The price of the line variable. -/
lemma bill_wJ (a : ℝ) :
    Bill (rootOrder j₀ e) v σ (fun _ => a) 0 (-a) (single (pinJ j₀ e 1) 1) :=
  bill_single (by simpa using pinJ_nonneg j₀ e 1) (by simp)

omit [Fintype J] in
/-- Arcs have nonnegative exponents. -/
lemma aground_curveJ (u : Polynomial K) : Aground (curveJ j₀ e u) := by
  rw [curveJ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_induction _ _ (fun _ _ => Aground.add) aground_zero
    fun n _ => (aground_C _).mul ((aground_single (pinJ_nonneg j₀ e 1)).pow n)

omit [Fintype J] in
/-- Peel off the constant term of an arc. -/
lemma curveJ_peel (u : Polynomial K) :
    curveJ j₀ e u = single (pinJ j₀ e 1) 1 * curveJ j₀ e (divX u) + C (u.coeff 0) := by
  simpa only [map_add, map_mul, curveJ_X, curveJ_C] using
    congrArg (curveJ j₀ e) (Polynomial.X_mul_divX_add u).symm

omit [Fintype J] in
/-- An arc without constant term is the line variable times an arc. -/
lemma curveJ_peel₀ {u : Polynomial K} (h : u.coeff 0 = 0) :
    curveJ j₀ e u = single (pinJ j₀ e 1) 1 * curveJ j₀ e (divX u) := by
  rw [curveJ_peel, h, map_zero, add_zero]

/-- The price of an arc, from bounds on its coefficients. -/
lemma bill_curveJ {u : Polynomial K} {a b : ℝ} (ha : infinity v ≤ a)
    (hu : ∀ n, ‖σ (u.coeff n)‖ ≤ exp (b + a * n)) :
    Bill (rootOrder j₀ e) v σ (fun _ => 20 * a) 0 (b + a) (curveJ j₀ e u) := by
  induction u using (InvImage.wf Polynomial.degree wellFounded_lt).induction generalizing b with
  | h u ih =>
    by_cases h : u = 0
    · rw [h, map_zero]
      exact bill_zero
    have g := ih (divX u) (Polynomial.degree_divX_lt h) (b := b + a) fun n => by
      rw [Polynomial.coeff_divX, show b + a + a * n = b + a * ((n + 1 : ℕ) : ℝ) by push_cast; ring]
      exact hu _
    have a0 := (infinity_nonneg _).trans ha
    have k := ((bill_wJ j₀ e _).mul g).mono_b (show _ ≤ b by linarith only [a0])
    rw [add_zero] at k
    rw [curveJ_peel]
    refine k.add (bill_C (b := b) (by simpa using hu 0)) ?_ ?_
    · intro hv
      rw [exp_add, ← mul_two]
      rw [hv, infinity_none] at ha
      exact mul_le_mul_of_nonneg_left (by linarith only [ha, add_one_le_exp a]) (exp_pos b).le
    · exact fun _ => by rw [max_self]; linarith only [a0]

/-- Ordinary centre: root order one, quotient by the line variable. -/
private def plain {cusp : Prop} (nc : ¬ cusp) {u : Polynomial K} (hu : u.coeff 0 = 0) :
    Factors 1 e j₀ cusp u where
  d := e
  prod := by simp
  smooth _ := rfl
  F n := curveJ j₀ e (divX u) ^ n.natAbs
  bot _ := (aground_curveJ _ _ _).pow _
  unit := by simp
  sum {m n} h := by
    rw [show (m + n).natAbs = m.natAbs + n.natAbs by have := h nc; omega, pow_add]
  line := by simpa using (curveJ_peel₀ j₀ e hu).symm
  flat n h hn := by
    rw [h]
    simp [hn]
  price {v σ a} he hu n := by
    have k : Bill (rootOrder j₀ e) v σ (fun _ => 20 * a) 0 (a + a) (curveJ j₀ e (divX u)) :=
      bill_curveJ j₀ e ((infinity_le_wild ..).trans he) fun t => by
        simpa only [Polynomial.coeff_divX, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
          add_comm] using hu (t + 1)
    rw [two_mul, mul_comm (a + a)]
    simpa using k.pow n.natAbs

private lemma unit_pow {U : (Puiseux J K)ˣ} {h : J → ℝ} {a : ℝ}
    (H : Bill (rootOrder j₀ e) v σ h 0 a ↑U)
    (G : Bill (rootOrder j₀ e) v σ h 0 a ↑U⁻¹) (n : ℤ) :
    Bill (rootOrder j₀ e) v σ h 0 (|(n : ℝ)| * a) ↑(U ^ n) := by
  rcases n with (n|n)
  · simpa using H.pow n
  · rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by rfl, Int.cast_neg, abs_neg,
      zpow_neg, zpow_natCast, ← inv_pow, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    simpa using G.pow (n + 1)

omit [Fintype J] in
private def tail (u : Polynomial K) : Puiseux J K :=
  single (pinJ j₀ e 1) 1 * curveJ j₀ e (divX (divX u))

omit [Fintype J] in
private lemma based_tail (u : Polynomial K) : Based (tail j₀ e u) :=
  (based_wJ j₀ e).mul (aground_curveJ _ _ _)

private lemma bill_tail {u : Polynomial K} {a : ℝ} (he : wild v e ≤ a)
    (hu : ∀ n, ‖σ (u.coeff n)‖ ≤ exp (a * n)) :
    Bill (rootOrder j₀ e) v σ (fun _ => 20 * a) 0 (-10 * wild v e) (tail j₀ e u) := by
  rw [tail, ← zero_add (0 : J → ℤ)]
  refine ((bill_wJ j₀ e _).mul (bill_curveJ (b := 2 * a) j₀ e
    ((infinity_le_wild ..).trans he) ?_)).mono_b (by linarith only [he, wild_nonneg v e])
  intro n
  rw [Polynomial.coeff_divX, Polynomial.coeff_divX,
    show 2 * a + a * n = a * ((n + 1 + 1 : ℕ) : ℝ) by push_cast; ring]
  exact hu _

variable [CharZero K]

/-- Cusp centre: root order `e`, a root of the arc divided by the line variable. -/
private def sharp {cusp : Prop} (c : cusp) {u : Polynomial K}
    (h0 : u.coeff 0 = 0) (h1 : u.coeff 1 = 1) :
    Factors e e j₀ cusp u where
  d := 1
  prod := by simp
  smooth nc := (nc c).elim
  F n := ↑(radical e (tail j₀ e u) ^ n)
  bot _ := radical_aground _ _ _
  unit := by simp
  sum _ := by rw [zpow_add, Units.val_mul]
  line := by
    have key : curveJ j₀ e (divX u) = 1 + tail j₀ e u := by
      rw [curveJ_peel, Polynomial.coeff_divX, h1, C_one, tail, add_comm]
    rw [zpow_natCast, Units.val_pow_eq_pow_val, radical_pow (based_tail _ _ _),
      curveJ_peel₀ j₀ e h0, key]
  flat n h _ := False.elim (by simp [h] at h1)
  price {v σ a} he hu n := by
    have b := bill_tail j₀ e he hu
    have h := based_tail j₀ e u
    refine (unit_pow j₀ e (b.radical h) (b.radical_inv h) n).mono_b ?_
    rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (2 * a)]
    have hi : infinity v ≤ 2 * a := by linarith only [he, infinity_le_wild v e, wild_nonneg v e]
    gcongr

/-- A thread exists: of root order one away from a cusp, and `e` at a cusp, where the arc has
linear term one. -/
theorem thread_exists {cusp : Prop} {r : ℕ+} {u : Polynomial K}
    (rs : ¬ cusp → r = 1) (rc : cusp → r = e)
    (h0 : u.coeff 0 = 0) (h1 : cusp → u.coeff 1 = 1) :
    Nonempty (Thread r e j₀ cusp u) := by
  by_cases h : cusp
  · rw [rc h]
    exact ⟨(sharp j₀ e h h0 (h1 h)).thread⟩
  · rw [rs h]
    exact ⟨(plain j₀ e h h0).thread⟩

/-! ## From a vertex sheet to an endpoint with a Taylor slide -/

variable {j₀ e} in
open PeriodBounds MarkedSystems HodgeBounds in
/-- Through a thread, a formal sheet at a vertex (the base fixed, the line coordinate sent to
`β c + z_r^r`) becomes a formal sheet that sends the line coordinate to `β c + u(z_e^e)`, with
the Taylor slide given by the stroke (openai/math's `raw_reed`). -/
theorem Thread.exists_slide {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A}
    {F : Torsor C.B G} {r : ℕ+} {cusp : Prop} {u : Polynomial K}
    {β : A → Puiseux J K} {c : A} {χ : F →+* Puiseux J K}
    (hβ : ∀ x, ∀ i ∈ (β x).support, i j₀ = 0)
    (hbase : ∀ x, χ (algebraMap C.B F (algebraMap A C.B x)) = β x)
    (hline : χ (algebraMap C.B F C.w) = β c + single (pinJ j₀ r 1) 1)
    (reg : ∀ y, Regular cusp j₀ (χ y)) (P : Thread r e j₀ cusp u) :
    ∃ (χ' : F →+* Puiseux J K) (t : F →+* PowerSeries (Puiseux J K)),
      (∀ x, χ' (algebraMap C.B F (algebraMap A C.B x)) = β x) ∧
      χ' (algebraMap C.B F C.w) =
        β c + Polynomial.eval₂ HahnSeries.C (single (pinJ j₀ e 1) 1) u ∧
      Jet.IsSlide C F χ' 1 t ∧ ∀ y, t y = P.stroke (χ y) := by
  let t : F →+* PowerSeries (Puiseux J K) := {
    toFun := fun y => P.stroke (χ y)
    map_one' := by rw [map_one, P.stroke_one]
    map_zero' := by rw [map_zero, P.stroke_zero]
    map_add' _ _ := by rw [map_add, P.stroke_add]
    map_mul' _ _ := by rw [map_mul, P.stroke_mul (reg _) (reg _)]
  }
  have bt (x : A) : t (algebraMap C.B F (algebraMap A C.B x)) = PowerSeries.C (β x) := by
    change P.stroke _ = _
    rw [hbase, P.stroke_stationary (hβ x)]
  have wt : t (algebraMap C.B F C.w) =
      PowerSeries.C (β c + curveJ j₀ e u) + PowerSeries.X := by
    change P.stroke _ = _
    rw [hline, P.stroke_add, P.stroke_stationary (hβ c), map_add, add_assoc]
    exact congrArg _ P.stroke_w
  have ct (y : F) : PowerSeries.constantCoeff.comp t y = PowerSeries.constantCoeff (t y) := rfl
  refine ⟨PowerSeries.constantCoeff.comp t, t, fun x => ?_, ?_,
    ⟨fun _ => rfl, fun x => ?_, ?_⟩, fun _ => rfl⟩
  · rw [ct, bt, PowerSeries.constantCoeff_C]
  · rw [ct, wt, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
    rfl
  · change t (algebraMap C.B F (algebraMap A C.B x)) = PowerSeries.C (PowerSeries.constantCoeff
      (t (algebraMap C.B F (algebraMap A C.B x))))
    rw [bt, PowerSeries.constantCoeff_C]
  · change t (algebraMap C.B F C.w) = PowerSeries.C (PowerSeries.constantCoeff
      (t (algebraMap C.B F C.w))) + PowerSeries.C 1 * PowerSeries.X
    rw [wt, map_add PowerSeries.constantCoeff, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, add_zero, map_one, one_mul]

end

end SectionConjecture.LogBound.MovingGates
