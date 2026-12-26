import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Algebra.Order.Ring.GeomSum

/-!
# Two roots that coalesce at a node of a plane curve

This file proves the analytic part of C2 step 6 of the plan on issue #2721 (issue #2993). For
`d ≥ 3` and `h, s ≥ 0` the equation `z ^ d - d h ^ (d - 1) z + (d - 1) h ^ d = -s` has exactly one
root in the closed sector `0 ≤ arg z ≤ π / d`, and this root depends continuously on `(h, s)` on
the closed quadrant, including both axes and the origin.

* Uniqueness (`eq_of_mem_sector`): if `z ≠ w` are two roots, then `∑ z ^ i w ^ (d - 1 - i)` is the
  real number `d h ^ (d - 1)`. In the sector each term has nonnegative imaginary part, so all the
  imaginary parts vanish, `z` and `w` are nonnegative reals, and both are equal to `h` by
  the inequality of arithmetic and geometric means (`real_root`).
* Existence (`exists_mem_sector`): on the ray of angle `θ` the imaginary part vanishes at the
  modulus `(d sin θ / sin (d θ)) ^ (1 / (d - 1))`, and the intermediate value theorem applies to
  the real part.
* Continuity: the roots are locally bounded (`norm_le_of_root`) and the sector is closed, so by
  uniqueness every limit point of the roots is the root at the limit parameter.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

/-- A rotation by half the angle between two successive d-th roots. -/
def rot (d : ℕ) : ℂ := Complex.exp ((↑(Real.pi / d) : ℂ) * Complex.I)

/-- After writing x = rot d * z, the equation for x becomes P d h z = -s. -/
def P (d : ℕ) (h : ℝ) (z : ℂ) : ℂ :=
  z ^ d - (d : ℂ) * (h : ℂ) ^ (d - 1) * z + ((d : ℂ) - 1) * (h : ℂ) ^ d

/-- The closed sector `0 ≤ arg z ≤ π / d`, given by two linear inequalities. -/
def sector (d : ℕ) : Set ℂ :=
  {z | 0 ≤ z.im ∧ z.im * Real.cos (Real.pi / d) ≤ z.re * Real.sin (Real.pi / d)}

/-- The sector is closed. -/
lemma isClosed_sector (d : ℕ) : IsClosed (sector d) :=
  (isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_le (Complex.continuous_im.mul continuous_const)
      (Complex.continuous_re.mul continuous_const))

/-- The angle `π / d` lies strictly between `0` and `π / 2`. -/
lemma angle_bounds {d : ℕ} (hd : 3 ≤ d) :
    0 < Real.pi / d ∧ Real.pi / d ≤ Real.pi / 3 ∧ (d : ℝ) * (Real.pi / d) = Real.pi := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hπ := Real.pi_pos
  exact ⟨by positivity, by gcongr, by field_simp⟩

/-- Points in polar form with angle in `[0, π / d]` are in the sector. -/
lemma polar_mem_sector {d : ℕ} (hd : 3 ≤ d) {r θ : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ θ)
    (h1 : θ ≤ Real.pi / d) : (r : ℂ) * Complex.exp (θ * Complex.I) ∈ sector d := by
  obtain ⟨ha, hb, -⟩ := angle_bounds hd
  have hπ := Real.pi_pos
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hs' : 0 ≤ Real.sin (Real.pi / d - θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at hs'
  have him : ((r : ℂ) * Complex.exp (θ * Complex.I)).im = r * Real.sin θ := by
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hre : ((r : ℂ) * Complex.exp (θ * Complex.I)).re = r * Real.cos θ := by
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  refine ⟨him ▸ mul_nonneg hr hs, ?_⟩
  rw [him, hre]
  nlinarith [mul_nonneg hr hs']

/-- Every point of the sector has a polar form with angle in `[0, π / d]`. -/
lemma exists_polar {d : ℕ} (hd : 3 ≤ d) {z : ℂ} (hz : z ∈ sector d) :
    ∃ r θ : ℝ, 0 ≤ r ∧ 0 ≤ θ ∧ θ ≤ Real.pi / d ∧ z = r * Complex.exp (θ * Complex.I) := by
  obtain ⟨ha, hb, -⟩ := angle_bounds hd
  have hπ := Real.pi_pos
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨0, 0, le_rfl, le_rfl, ha.le, by simp⟩
  refine ⟨‖z‖, z.arg, norm_nonneg z, Complex.arg_nonneg_iff.2 hz.1, ?_,
    (Complex.norm_mul_exp_arg_mul_I z).symm⟩
  by_contra! hlt
  have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hlt)
    (by linarith [Complex.arg_le_pi z])
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h2 := hz.2
  rw [← Complex.norm_mul_sin_arg z, ← Complex.norm_mul_cos_arg z] at h2
  rw [Real.sin_sub] at hs
  nlinarith [mul_pos hn hs]

/-- On the nonnegative reals the only solution of `P d h x = -s` with `s ≥ 0` is `x = h`, and
then `s = 0`. -/
lemma real_root {d : ℕ} (hd : 3 ≤ d) {h s x : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s) (hx : 0 ≤ x)
    (hP : P d h x = -(s : ℂ)) : x = h ∧ s = 0 := by
  have hR : x ^ d - d * h ^ (d - 1) * x + (d - 1) * h ^ d = -s := by
    unfold P at hP
    exact_mod_cast hP
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : n ≠ 0 := by omega
  simp only [Nat.add_sub_cancel] at hR
  push_cast at hR
  have hmono : ∀ m : ℕ, 0 ≤ (x - h) * (x ^ (m + 1) - h ^ (m + 1)) := by
    intro m
    rcases le_total x h with hxh | hxh
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (by linarith [pow_le_pow_left₀ hx hxh (m + 1)])
    · exact mul_nonneg (by linarith) (by linarith [pow_le_pow_left₀ hh hxh (m + 1)])
  -- the inequality of arithmetic and geometric means, by induction
  have key : ∀ m : ℕ, 0 ≤ x ^ (m + 1) - (m + 1) * h ^ m * x + m * h ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hm := hmono m
      have := mul_nonneg hh ih
      push_cast
      ring_nf at this hm ⊢
      linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := mul_nonneg hh (key m)
  have hm := hmono m
  have hsum : (x - h) * (x ^ (m + 1) - h ^ (m + 1))
      + h * (x ^ (m + 1) - (m + 1) * h ^ m * x + m * h ^ (m + 1)) = -s := by
    rw [← hR]
    push_cast
    ring
  have hz : (x - h) * (x ^ (m + 1) - h ^ (m + 1)) = 0 := by linarith
  refine ⟨?_, by linarith⟩
  rcases mul_eq_zero.1 hz with h' | h'
  · linarith
  · exact (pow_left_inj₀ hx hh hn).1 (sub_eq_zero.1 h')

/-- A point of the sector with vanishing imaginary part is a nonnegative real number. -/
lemma eq_ofReal_of_im_eq_zero {d : ℕ} (hd : 3 ≤ d) {z : ℂ} (hz : z ∈ sector d)
    (h0 : z.im = 0) : 0 ≤ z.re ∧ z = (z.re : ℂ) := by
  obtain ⟨ha, hb, -⟩ := angle_bounds hd
  have hs := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have h2 := hz.2
  rw [h0, zero_mul] at h2
  exact ⟨nonneg_of_mul_nonneg_left h2 hs, Complex.ext (by simp) (by simp [h0])⟩

/-- The imaginary part of a product of powers of two numbers in polar form. -/
lemma im_polar_mul (r r' θ θ' : ℝ) (i j : ℕ) :
    (((r : ℂ) * Complex.exp (θ * Complex.I)) ^ i *
      ((r' : ℂ) * Complex.exp (θ' * Complex.I)) ^ j).im =
      r ^ i * r' ^ j * Real.sin (i * θ + j * θ') := by
  have : ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ i *
      ((r' : ℂ) * Complex.exp (θ' * Complex.I)) ^ j =
      ((r ^ i * r' ^ j : ℝ) : ℂ) * Complex.exp ((i * θ + j * θ' : ℝ) * Complex.I) := by
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_mul_mul_comm,
      ← Complex.exp_add]
    push_cast
    ring_nf
  rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- A power `z ^ (d - 1)` of a point of the sector is real only if the point is real. -/
lemma im_eq_zero_of_pow {d : ℕ} (hd : 3 ≤ d) {z : ℂ} (hz : z ∈ sector d)
    (h0 : (z ^ (d - 1)).im = 0) : z.im = 0 := by
  obtain ⟨ha, hb, hc⟩ := angle_bounds hd
  obtain ⟨r, θ, hr, h1, h2, rfl⟩ := exists_polar hd hz
  have e := im_polar_mul r 0 θ 0 (d - 1) 0
  simp only [pow_zero, mul_one, CharP.cast_eq_zero, zero_mul, add_zero] at e
  rw [e] at h0
  have him : ((r : ℂ) * Complex.exp (θ * Complex.I)).im = r * Real.sin θ := by
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [him]
  rcases mul_eq_zero.1 h0 with h | h
  · rw [eq_zero_of_pow_eq_zero h, zero_mul]
  · rcases h1.eq_or_lt with rfl | hpos
    · simp
    · have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
      have hcast : ((d - 1 : ℕ) : ℝ) = d - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at h
      have := Real.sin_pos_of_pos_of_lt_pi (x := (d - 1) * θ) (by nlinarith) (by nlinarith)
      linarith

/-- For `h, s ≥ 0` the equation `P d h z = -s` has at most one root in the sector. -/
lemma eq_of_mem_sector {d : ℕ} (hd : 3 ≤ d) {h s : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s) {z w : ℂ}
    (hz : z ∈ sector d) (hw : w ∈ sector d) (hPz : P d h z = -(s : ℂ))
    (hPw : P d h w = -(s : ℂ)) : z = w := by
  by_contra hne
  obtain ⟨ha, hb, hc⟩ := angle_bounds hd
  have hsum : ∑ i ∈ Finset.range d, z ^ i * w ^ (d - 1 - i) = ((d * h ^ (d - 1) : ℝ) : ℂ) := by
    apply mul_right_cancel₀ (sub_ne_zero.2 hne)
    rw [geom_sum₂_mul]
    unfold P at hPz hPw
    push_cast
    linear_combination hPz - hPw
  have him := congrArg Complex.im hsum
  rw [Complex.im_sum, Complex.ofReal_im] at him
  have hnn : ∀ i ∈ Finset.range d, 0 ≤ (z ^ i * w ^ (d - 1 - i)).im := by
    intro i hi
    have hi' : i + (d - 1 - i) + 1 = d := by have := Finset.mem_range.1 hi; omega
    obtain ⟨r, θ, hr, h1, h2, rfl⟩ := exists_polar hd hz
    obtain ⟨r', θ', hr', h1', h2', rfl⟩ := exists_polar hd hw
    rw [im_polar_mul]
    generalize d - 1 - i = j at hi'
    have hij : (i : ℝ) + j + 1 = d := by exact_mod_cast hi'
    refine mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
    calc i * θ + j * θ' ≤ i * (Real.pi / d) + j * (Real.pi / d) := by gcongr
      _ ≤ (d : ℝ) * (Real.pi / d) := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) ha.le
      _ = Real.pi := hc
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 him
  have hw0 : w.im = 0 := im_eq_zero_of_pow hd hw (by
    simpa using hall 0 (Finset.mem_range.2 (by omega)))
  have hz0 : z.im = 0 := im_eq_zero_of_pow hd hz (by
    simpa using hall (d - 1) (Finset.mem_range.2 (by omega)))
  obtain ⟨hz1, hz2⟩ := eq_ofReal_of_im_eq_zero hd hz hz0
  obtain ⟨hw1, hw2⟩ := eq_ofReal_of_im_eq_zero hd hw hw0
  rw [hz2] at hPz
  rw [hw2] at hPw
  exact hne (by rw [hz2, hw2, (real_root hd hh hs hz1 hPz).1, (real_root hd hh hs hw1 hPw).1])

/-- The normalized equation (`h = 1`) has a root in the sector for every `u ≥ 0`. -/
lemma exists_mem_sector_one {d : ℕ} (hd : 3 ≤ d) {u : ℝ} (hu : 0 ≤ u) :
    ∃ z ∈ sector d, P d 1 z = -(u : ℂ) := by
  obtain ⟨ha, hb, hc⟩ := angle_bounds hd
  have hπ := Real.pi_pos
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set b := Real.pi / d with hbdef
  -- the modulus on the ray of angle `θ`
  let q : ℝ → ℝ := fun θ => Real.sinc θ / Real.sinc (d * θ)
  let R : ℝ → ℝ := fun θ => q θ ^ (1 / ((d - 1 : ℕ) : ℝ))
  let f : ℝ → ℝ := fun θ => R θ ^ d * Real.cos (d * θ) - d * R θ * Real.cos θ + (d - 1)
  have hsinc : ∀ x : ℝ, 0 ≤ x → x < Real.pi → 0 < Real.sinc x := by
    intro x h0 h1
    rcases h0.eq_or_lt with rfl | h0
    · simp
    · rw [Real.sinc_of_ne_zero h0.ne']
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi h0 h1) h0
  have hdθ : ∀ θ, θ < b → d * θ < Real.pi := fun θ h => by
    rw [← hc]; exact mul_lt_mul_of_pos_left h (by linarith)
  have hq : ∀ θ, 0 ≤ θ → θ < b → 0 < q θ := fun θ h0 h1 =>
    div_pos (hsinc θ h0 (by linarith)) (hsinc _ (by positivity) (hdθ θ h1))
  have hRc : ContinuousOn R (Set.Ico 0 b) := by
    refine ContinuousOn.rpow_const ?_ fun θ hθ => Or.inl (hq θ hθ.1 hθ.2).ne'
    refine ContinuousOn.div Real.continuous_sinc.continuousOn
      (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).continuousOn
      fun θ hθ => (hsinc _ (mul_nonneg (by linarith) hθ.1) (hdθ θ hθ.2)).ne'
  have hfc : ContinuousOn f (Set.Ico 0 b) := by
    refine ContinuousOn.add (ContinuousOn.sub ((hRc.pow d).mul ?_)
      ((continuousOn_const.mul hRc).mul Real.continuous_cos.continuousOn)) continuousOn_const
    exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hf0 : f 0 = 0 := by simp [f, R, q]
  have hn0 : (0 : ℝ) < 1 / ((d - 1 : ℕ) : ℝ) := by
    have : 0 < d - 1 := by omega
    positivity
  -- the modulus tends to infinity at the end of the interval
  have hRt : Filter.Tendsto R (nhdsWithin b (Set.Iio b)) Filter.atTop := by
    refine (tendsto_rpow_atTop hn0).comp ?_
    have hev : ∀ᶠ θ in nhdsWithin b (Set.Iio b), 0 < θ ∧ θ < b :=
      ((lt_mem_nhds ha).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    refine Filter.Tendsto.pos_mul_atTop (hsinc b ha.le (by linarith))
      (Real.continuous_sinc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.Tendsto.comp tendsto_inv_nhdsGT_zero ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun θ hθ =>
      hsinc _ (mul_nonneg (by linarith) hθ.1.le) (hdθ θ hθ.2)⟩
    have hcs : Continuous fun θ : ℝ => Real.sinc (d * θ) :=
      Real.continuous_sinc.comp (continuous_const.mul continuous_id)
    have := hcs.tendsto b
    rw [hc, Real.sinc_of_ne_zero hπ.ne', Real.sin_pi, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- so the real part takes a value at most `-u`
  obtain ⟨θ₁, ⟨hθa, hθb⟩, hRθ⟩ : ∃ θ₁, (b / 2 < θ₁ ∧ θ₁ < b) ∧ 2 * (u + d) ≤ R θ₁ :=
    ((((lt_mem_nhds (half_lt_self ha)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Iio b))).and (hRt.eventually_ge_atTop _)).exists
  have hθ0 : 0 < θ₁ := by linarith
  have hf1 : f θ₁ ≤ -u := by
    have hcos1 : Real.cos (d * θ₁) ≤ 0 := by
      refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
      · nlinarith
      · linarith [hdθ θ₁ hθb]
    have hcos2 : 1 / 2 ≤ Real.cos θ₁ := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0.le (by linarith) (by linarith)
    have hR0 : 0 ≤ R θ₁ := by linarith
    have e1 : R θ₁ ^ d * Real.cos (d * θ₁) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hR0 d) hcos1
    have e2 : (2 * (u + d)) * (1 / 2) ≤ R θ₁ * Real.cos θ₁ :=
      mul_le_mul hRθ hcos2 (by norm_num) hR0
    have e3 : u + d ≤ d * (R θ₁ * Real.cos θ₁) := by nlinarith
    simp only [f]
    nlinarith
  obtain ⟨θ, hθ, hfθ⟩ := intermediate_value_Icc' hθ0.le
    (hfc.mono fun x hx => ⟨hx.1, hx.2.trans_lt hθb⟩) (show -u ∈ Set.Icc (f θ₁) (f 0) from
      ⟨hf1, by rw [hf0]; linarith⟩)
  have hθb' : θ < b := hθ.2.trans_lt hθb
  have hqθ := hq θ hθ.1 hθb'
  refine ⟨R θ * Complex.exp (θ * Complex.I),
    polar_mem_sector hd (Real.rpow_nonneg hqθ.le _) hθ.1 hθb'.le, ?_⟩
  have hpow : R θ ^ (d - 1) = q θ := by
    simp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hqθ.le, one_div_mul_cancel, Real.rpow_one]
    have : d - 1 ≠ 0 := by omega
    exact_mod_cast this
  have hsin : ∀ x : ℝ, Real.sin x = x * Real.sinc x := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [Real.sinc_of_ne_zero hx]; field_simp
  have himz : R θ ^ d * Real.sin (d * θ) = d * R θ * Real.sin θ := by
    have hne := (hsinc (d * θ) (mul_nonneg (by linarith) hθ.1) (hdθ θ hθb')).ne'
    have : R θ ^ d = q θ * R θ := by
      rw [← hpow, ← pow_succ]; congr 1; omega
    rw [this, hsin, hsin θ]
    simp only [q]
    field_simp
  have hexp : ((R θ : ℂ) * Complex.exp (θ * Complex.I)) ^ d =
      ((R θ ^ d : ℝ) : ℂ) * Complex.exp ((d * θ : ℝ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  unfold P
  rw [hexp]
  have e1 : (Complex.exp ((d * θ : ℝ) * Complex.I)) =
      (Real.cos (d * θ) : ℂ) + Real.sin (d * θ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have e2 : (Complex.exp ((θ : ℂ) * Complex.I)) =
      (Real.cos θ : ℂ) + Real.sin θ * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [e1, e2]
  have hfθ' := congrArg (fun x : ℝ => (x : ℂ)) hfθ
  have himz' := congrArg (fun x : ℝ => (x : ℂ)) himz
  simp only [f, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_natCast, Complex.ofReal_one] at hfθ' himz'
  simp only [Complex.ofReal_one, one_pow, mul_one]
  linear_combination hfθ' + Complex.I * himz'

/-- The point `rot d * s ^ (1 / d)` is a root in the sector for `h = 0`. -/
lemma root_zero {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 ≤ s) :
    rot d * (↑(s ^ (1 / (d : ℝ))) : ℂ) ∈ sector d ∧
      P d 0 (rot d * (↑(s ^ (1 / (d : ℝ))) : ℂ)) = -(s : ℂ) := by
  obtain ⟨ha, hb, hc⟩ := angle_bounds hd
  have hd0 : d ≠ 0 := by omega
  constructor
  · rw [mul_comm]
    exact polar_mem_sector hd (Real.rpow_nonneg hs _) ha.le le_rfl
  · have h1 : rot d ^ d = -1 := by
      rw [rot, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_pi_mul_I]
      congr 2
      exact_mod_cast hc
    have h2 : (s ^ (1 / (d : ℝ))) ^ d = s := by
      rw [one_div, Real.rpow_inv_natCast_pow hs hd0]
    unfold P
    rw [mul_pow, h1, ← Complex.ofReal_pow, h2, Complex.ofReal_zero,
      zero_pow (by omega : d - 1 ≠ 0), zero_pow hd0]
    ring

/-- For all `h, s ≥ 0` the equation `P d h z = -s` has a root in the sector. -/
lemma exists_mem_sector {d : ℕ} (hd : 3 ≤ d) {h s : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s) :
    ∃ z ∈ sector d, P d h z = -(s : ℂ) := by
  rcases hh.eq_or_lt with rfl | hh
  · exact ⟨_, root_zero hd hs⟩
  obtain ⟨z, hz, hP⟩ := exists_mem_sector_one hd (u := s / h ^ d) (by positivity)
  refine ⟨h * z, ⟨?_, ?_⟩, ?_⟩
  · rw [Complex.im_ofReal_mul]
    exact mul_nonneg hh.le hz.1
  · rw [Complex.im_ofReal_mul, Complex.re_ofReal_mul, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hz.2 hh.le
  · have hne : (h : ℂ) ^ d ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hh.ne')
    have e : (h : ℂ) ^ (d - 1) * h = (h : ℂ) ^ d := by
      rw [← pow_succ]; congr 1; omega
    have hscale : P d h (h * z) = (h : ℂ) ^ d * P d 1 z := by
      unfold P
      rw [mul_pow]
      simp only [Complex.ofReal_one, one_pow, mul_one]
      linear_combination (-(d : ℂ) * z) * e
    rw [hscale, hP]
    push_cast
    field_simp

/-- An a priori bound for the roots, continuous in the parameters. -/
lemma norm_le_of_root {d : ℕ} (hd : 3 ≤ d) {h s : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s) {z : ℂ}
    (hP : P d h z = -(s : ℂ)) : ‖z‖ ≤ 1 + (s + d * h ^ (d - 1) + (d - 1) * h ^ d) := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hA : 0 ≤ d * h ^ (d - 1) := by positivity
  have hB : 0 ≤ (d - 1) * h ^ d := mul_nonneg (by linarith) (by positivity)
  rcases le_total ‖z‖ 1 with h1 | h1
  · linarith
  have hz : z ^ d = ((d * h ^ (d - 1) : ℝ) : ℂ) * z + ((-(s + (d - 1) * h ^ d) : ℝ) : ℂ) := by
    unfold P at hP
    push_cast
    linear_combination hP
  have hn : ‖z‖ ^ d ≤ d * h ^ (d - 1) * ‖z‖ + (s + (d - 1) * h ^ d) := by
    rw [← norm_pow, hz]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg hA, abs_of_nonneg (by linarith)]
  have h2 : ‖z‖ * ‖z‖ ≤ ‖z‖ ^ d := by
    rw [← sq]; exact pow_le_pow_right₀ h1 (by omega)
  have h4 : ‖z‖ * ‖z‖ ≤ (s + d * h ^ (d - 1) + (d - 1) * h ^ d) * ‖z‖ := by
    nlinarith
  linarith [le_of_mul_le_mul_right h4 (by linarith)]

/-- `P` is jointly continuous. -/
lemma continuous_P (d : ℕ) : Continuous fun p : ℝ × ℂ => P d p.1 p.2 := by
  unfold P
  have := Complex.continuous_ofReal
  fun_prop

/-- The upper branch of the vanishing pair, including both axes of the quadrant.

The value `z (h, s)` is the unique root of `P d h z = -s` in the closed sector
`0 ≤ arg z ≤ π / d`; continuity follows from uniqueness and the local boundedness of the roots. -/
theorem upper_branch (d : ℕ) (hd : 3 ≤ d) :
    ∃ z : ℝ × ℝ → ℂ,
      ContinuousOn z (Set.Ici 0 ×ˢ Set.Ici 0) ∧
      (∀ h : ℝ, 0 ≤ h → z (h, 0) = (h : ℂ)) ∧
      (∀ s : ℝ, 0 ≤ s → z (0, s) = rot d * (↑(s ^ (1 / (d : ℝ))) : ℂ)) ∧
      (∀ h s : ℝ, 0 ≤ h → 0 ≤ s → P d h (z (h, s)) = -(s : ℂ)) ∧
      (∀ h s : ℝ, 0 ≤ h → 0 < s → 0 < (z (h, s)).im) := by
  have hex : ∀ p : ℝ × ℝ, ∃ z : ℂ, 0 ≤ p.1 → 0 ≤ p.2 →
      z ∈ sector d ∧ P d p.1 z = -(p.2 : ℂ) := by
    intro p
    by_cases hp : 0 ≤ p.1 ∧ 0 ≤ p.2
    · obtain ⟨z, hz⟩ := exists_mem_sector hd hp.1 hp.2
      exact ⟨z, fun _ _ => hz⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose z hz using hex
  refine ⟨z, ?_, ?_, ?_, fun h s hh hs => (hz (h, s) hh hs).2, ?_⟩
  · rintro p ⟨hp1, hp2⟩
    let B : ℝ × ℝ → ℝ := fun q => 1 + (q.2 + d * q.1 ^ (d - 1) + (d - 1) * q.1 ^ d)
    have hB : Continuous B := by fun_prop
    have hmem : ∀ᶠ q in nhdsWithin p (Set.Ici 0 ×ˢ Set.Ici 0),
        q ∈ (Set.Ici 0 ×ˢ Set.Ici 0 : Set (ℝ × ℝ)) := self_mem_nhdsWithin
    have hbd : ∀ᶠ q in nhdsWithin p (Set.Ici 0 ×ˢ Set.Ici 0),
        z q ∈ Metric.closedBall (0 : ℂ) (B p + 1) := by
      filter_upwards [hmem, (hB.tendsto p).mono_left nhdsWithin_le_nhds
        (gt_mem_nhds (lt_add_one (B p)))] with q hq hq'
      rw [mem_closedBall_zero_iff]
      exact (norm_le_of_root hd hq.1 hq.2 (hz q hq.1 hq.2).2).trans (le_of_lt hq')
    refine (isCompact_closedBall (0 : ℂ) (B p + 1)).tendsto_nhds_of_unique_mapClusterPt hbd ?_
    intro y _ hy
    obtain ⟨U, hU, hUy⟩ := mapClusterPt_iff_ultrafilter.1 hy
    have hUp : Filter.Tendsto id (U : Filter (ℝ × ℝ)) (nhds p) :=
      hU.trans nhdsWithin_le_nhds
    have hUm := hU hmem
    have hyS : y ∈ sector d := (isClosed_sector d).mem_of_tendsto hUy
      (Filter.mem_of_superset hUm fun q hq => (hz q hq.1 hq.2).1)
    have hl : Filter.Tendsto (fun q => P d q.1 (z q)) (U : Filter (ℝ × ℝ))
        (nhds (P d p.1 y)) :=
      ((continuous_P d).tendsto (p.1, y)).comp
        (((continuous_fst.tendsto p).comp hUp).prodMk_nhds hUy)
    have hr : Filter.Tendsto (fun q : ℝ × ℝ => -(q.2 : ℂ)) (U : Filter (ℝ × ℝ))
        (nhds (-(p.2 : ℂ))) :=
      ((Complex.continuous_ofReal.comp continuous_snd).neg.tendsto p).comp hUp
    have hyP : P d p.1 y = -(p.2 : ℂ) := tendsto_nhds_unique
      (hl.congr' (Filter.mem_of_superset hUm fun q hq => (hz q hq.1 hq.2).2)) hr
    exact eq_of_mem_sector hd hp1 hp2 hyS (hz p hp1 hp2).1 hyP (hz p hp1 hp2).2
  · intro h hh
    obtain ⟨h1, h2⟩ := hz (h, 0) hh le_rfl
    refine eq_of_mem_sector hd hh le_rfl h1 ?_ h2 ?_
    · simpa using polar_mem_sector hd hh le_rfl (angle_bounds hd).1.le
    · have e : (h : ℂ) ^ (d - 1) * h = (h : ℂ) ^ d := by
        rw [← pow_succ]; congr 1; omega
      unfold P
      push_cast
      linear_combination (-(d : ℂ)) * e
  · intro s hs
    obtain ⟨h1, h2⟩ := hz (0, s) le_rfl hs
    obtain ⟨h3, h4⟩ := root_zero hd hs
    exact eq_of_mem_sector hd le_rfl hs h1 h3 h2 h4
  · intro h s hh hs
    obtain ⟨h1, h2⟩ := hz (h, s) hh hs.le
    refine lt_of_le_of_ne h1.1 fun h0 => ?_
    obtain ⟨h3, h4⟩ := eq_ofReal_of_im_eq_zero hd h1 h0.symm
    rw [h4] at h2
    exact hs.ne' (real_root hd hh hs.le h3 h2).2

end SectionConjecture.LogBound.PlaneAnchor.Fermat
