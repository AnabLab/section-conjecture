import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# A neck chart for the Legendre cubic at its node

Write the affine Legendre cubic as `y² = x (x - 1) (x - w²)`. At `w = 0` it has a node at the
origin, whose two branches lift to the points `z = i` and `z = -i` of the normalization
`x = z² + 1`, `y = x z`. With `slope x` the branch of `√(x - 1)` equal to `i` at `0`, the maps
`toNeck` and `fromNeck` are mutually inverse analytic changes of coordinates `(x, y, w) ↔ (u, v, w)`
with `x = u + v + w² / 2` and `y = (u - v) slope x`. In them the cubic becomes `u v = w⁴ / 16`,
because `y² - x (x - 1) (x - w²) = (x - 1) (w⁴ / 4 - 4 u v)`. `plumbing` collects what the C2
curve construction uses.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.CubicNeck

/-- The branch of the square root of x − 1 taking the value i at zero. -/
def slope (x : ℂ) : ℂ :=
  Complex.I * Complex.exp (Complex.log (1 - x) / 2)

/-- The affine normalization at w = 0, in coordinates (x,y,w). -/
def param (z : ℂ) : ℂ × ℂ × ℂ :=
  (z ^ 2 + 1, (z ^ 2 + 1) * z, 0)

def toNeck (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  let a := p.1 - p.2.2 ^ 2 / 2
  let b := p.2.1 / slope p.1
  ((a + b) / 2, (a - b) / 2, p.2.2)

def fromNeck (q : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  let x := q.1 + q.2.1 + q.2.2 ^ 2 / 2
  (x, (q.1 - q.2.1) * slope x, q.2.2)

/-- The slope never vanishes. -/
lemma slope_ne_zero (x : ℂ) : slope x ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)

/-- Away from `x = 1`, the slope is a square root of `x - 1`. -/
lemma slope_sq {x : ℂ} (hx : x ≠ 1) : slope x ^ 2 = x - 1 := by
  have h : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have e : Complex.exp (Complex.log (1 - x) / 2) ^ 2 = 1 - x := by
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log h]
  rw [slope, mul_pow, Complex.I_sq, e]
  ring

/-- Inside the unit disc, `1 - x` lies in the slit plane. -/
lemma one_sub_mem_slitPlane {x : ℂ} (hx : ‖x‖ < 1) : 1 - x ∈ Complex.slitPlane := by
  simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (z := -x) (by simpa using hx)

/-- The slope is analytic on the unit disc. -/
lemma analyticAt_slope {x : ℂ} (hx : ‖x‖ < 1) : AnalyticAt ℂ slope x := by
  have h := one_sub_mem_slitPlane hx
  unfold slope
  fun_prop (disch := assumption)

/-- `toNeck` evaluated on a triple. -/
lemma toNeck_apply (x y w : ℂ) :
    toNeck (x, y, w) =
      ((x - w ^ 2 / 2 + y / slope x) / 2, (x - w ^ 2 / 2 - y / slope x) / 2, w) := rfl

/-- `fromNeck` evaluated on a triple. -/
lemma fromNeck_apply (u v w : ℂ) :
    fromNeck (u, v, w) = (u + v + w ^ 2 / 2, (u - v) * slope (u + v + w ^ 2 / 2), w) := rfl

/-- `fromNeck` is a left inverse of `toNeck` everywhere. -/
lemma fromNeck_toNeck (p : ℂ × ℂ × ℂ) : fromNeck (toNeck p) = p := by
  obtain ⟨x, y, w⟩ := p
  have hx : (x - w ^ 2 / 2 + y / slope x) / 2 + (x - w ^ 2 / 2 - y / slope x) / 2 + w ^ 2 / 2 =
      x := by ring
  have hy : (x - w ^ 2 / 2 + y / slope x) / 2 - (x - w ^ 2 / 2 - y / slope x) / 2 =
      y / slope x := by ring
  rw [toNeck_apply, fromNeck_apply, hx, hy, div_mul_cancel₀ y (slope_ne_zero x)]

/-- `toNeck` is a left inverse of `fromNeck` everywhere. -/
lemma toNeck_fromNeck (q : ℂ × ℂ × ℂ) : toNeck (fromNeck q) = q := by
  obtain ⟨u, v, w⟩ := q
  rw [fromNeck_apply, toNeck_apply, mul_div_cancel_right₀ _ (slope_ne_zero _)]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring

/-- The neck coordinates of `p` add up to its first coordinate. -/
lemma toNeck_sum (p : ℂ × ℂ × ℂ) :
    (toNeck p).1 + (toNeck p).2.1 + (toNeck p).2.2 ^ 2 / 2 = p.1 := by
  simp only [toNeck]
  ring

/-- `toNeck` is analytic where the first coordinate lies in the unit disc. -/
lemma analyticAt_toNeck {p : ℂ × ℂ × ℂ} (hp : ‖p.1‖ < 1) : AnalyticAt ℂ toNeck p := by
  have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.1) p := analyticAt_fst
  have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.2.1) p := analyticAt_fst.comp analyticAt_snd
  have h3 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.2.2) p := analyticAt_snd.comp analyticAt_snd
  have hs : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => slope q.1) p := (analyticAt_slope hp).comp h1
  have ha : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.1 - q.2.2 ^ 2 / 2) p :=
    h1.fun_sub (h3.fun_pow 2).div_const
  have hb : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.2.1 / slope q.1) p :=
    h2.fun_div hs (slope_ne_zero _)
  exact (ha.fun_add hb).div_const.prod ((ha.fun_sub hb).div_const.prod h3)

/-- `fromNeck` is analytic where the recovered first coordinate lies in the unit disc. -/
lemma analyticAt_fromNeck {q : ℂ × ℂ × ℂ} (hq : ‖q.1 + q.2.1 + q.2.2 ^ 2 / 2‖ < 1) :
    AnalyticAt ℂ fromNeck q := by
  have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.1) q := analyticAt_fst
  have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.2.1) q := analyticAt_fst.comp analyticAt_snd
  have h3 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.2.2) q := analyticAt_snd.comp analyticAt_snd
  have hx : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.1 + q.2.1 + q.2.2 ^ 2 / 2) q :=
    (h1.fun_add h2).fun_add (h3.fun_pow 2).div_const
  have hs := (analyticAt_slope hq).comp_of_eq hx rfl
  exact hx.prod (((h1.fun_sub h2).fun_mul hs).prod h3)

/-- An ambient analytic chart preserving w, with the u-axis on the +i
branch and the v-axis on the −i branch. The inverse includes the closed
box needed for a radial collapse. -/
theorem plumbing :
    let U : Set (ℂ × ℂ × ℂ) := {p | ‖p.1‖ < 1}
    let V : Set (ℂ × ℂ × ℂ) := {q | ‖q.1 + q.2.1 + q.2.2 ^ 2 / 2‖ < 1}
    AnalyticOnNhd ℂ toNeck U ∧ AnalyticOnNhd ℂ fromNeck V ∧
    Set.MapsTo toNeck U V ∧ Set.MapsTo fromNeck V U ∧
    Set.InvOn fromNeck toNeck U V ∧
    (∀ u v w : ℂ, ‖u‖ ≤ 1/4 → ‖v‖ ≤ 1/4 → ‖w‖ ≤ 1/2 → (u, v, w) ∈ V) ∧
    (∀ u v w : ℂ, (u, v, w) ∈ V →
      let p := fromNeck (u, v, w)
      p.2.1 ^ 2 = p.1 * (p.1 - 1) * (p.1 - w ^ 2) ↔ u * v = w ^ 4 / 16) ∧
    AnalyticOnNhd ℂ slope (Metric.ball 0 1) ∧ slope 0 = Complex.I ∧
    ∀ x : ℂ, ‖x‖ < 1 →
      slope x ^ 2 = x - 1 ∧
      fromNeck (x, 0, 0) = param (slope x) ∧
      fromNeck (0, x, 0) = param (-slope x) := by
  intro U V
  have ne_one : ∀ {x : ℂ}, ‖x‖ < 1 → x ≠ 1 := by
    rintro x hx rfl
    simp at hx
  refine ⟨fun p hp => analyticAt_toNeck hp, fun q hq => analyticAt_fromNeck hq,
    fun p (hp : ‖p.1‖ < 1) => ?_, fun q hq => hq,
    ⟨fun p _ => fromNeck_toNeck p, fun q _ => toNeck_fromNeck q⟩, ?_, ?_,
    fun x hx => analyticAt_slope (mem_ball_zero_iff.mp hx), by simp [slope], ?_⟩
  · change ‖(toNeck p).1 + (toNeck p).2.1 + (toNeck p).2.2 ^ 2 / 2‖ < 1
    rw [toNeck_sum]
    exact hp
  · intro u v w hu hv hw
    change ‖u + v + w ^ 2 / 2‖ < 1
    have hw2 : ‖w ^ 2 / 2‖ = ‖w‖ ^ 2 / 2 := by simp
    have := norm_add₃_le (a := u) (b := v) (c := w ^ 2 / 2)
    nlinarith [norm_nonneg w]
  · intro u v w (hV : ‖u + v + w ^ 2 / 2‖ < 1)
    have hsq := slope_sq (ne_one hV)
    have hx : u + v + w ^ 2 / 2 - 1 ≠ 0 := sub_ne_zero.mpr (ne_one hV)
    change ((u - v) * slope (u + v + w ^ 2 / 2)) ^ 2 =
        (u + v + w ^ 2 / 2) * (u + v + w ^ 2 / 2 - 1) * (u + v + w ^ 2 / 2 - w ^ 2) ↔
      u * v = w ^ 4 / 16
    rw [mul_pow, hsq]
    constructor
    · intro h
      have h' : (u + v + w ^ 2 / 2 - 1) * (w ^ 4 / 4 - 4 * (u * v)) = 0 := by
        linear_combination h
      linear_combination (-1 / 4 : ℂ) * (mul_eq_zero.mp h').resolve_left hx
    · intro h
      linear_combination (-4 : ℂ) * (u + v + w ^ 2 / 2 - 1) * h
  · intro x hx
    have hsq := slope_sq (ne_one hx)
    refine ⟨hsq, ?_, ?_⟩
    · rw [fromNeck_apply, param, hsq]
      simp
    · rw [fromNeck_apply, param, neg_sq, hsq]
      simp

end SectionConjecture.LogBound.PlaneAnchor.CubicNeck
