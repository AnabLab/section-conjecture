import SectionConjecture.LogBound.FourierPump.Pump

/-!
# The evaluation of the Fourier conjugate at a finite place

Part of #2101 (package F of #2098), for the leaf gates of the receiver (#2130). `FullRows.leafGate`
is the Fourier conjugate `pump` of the sampled operator in the sampling variable `js` and the cusp
root `jc` (addendum, proof of Proposition L22.1, item (W1); trmean.tex, proof of `lem:compile5`).
`FourierPump.pump_eval` evaluates it along an embedding into `ℂ`. At the receiver the evaluation is
along an embedding into a complete normed field such as `ℂ_[p]`, with a primitive `n`-th root `ω`
of unity there.

The evaluation of the conjugate is determined by the evaluations of the original matrix at all the
phased arguments `js ↦ ω ^ m • js`, `jc ↦ θ ^ b • jc` (`θ` the image of the primitive `d`-th root
`ζ`): its entry at `((l, b, x), (l', b', y))` vanishes for `b ≠ b'`, and otherwise is the finite
Fourier projection `n⁻¹ ∑ₘ (ω ^ m) ^ (-(l - l')) · (evaluation at the phase (m, b))` onto the
terms whose sampling exponent is `≡ l - l' (mod n)` (`coeffM_pump`). Equality of the evaluations at
one argument alone would not suffice: `1 + (s - s₀) E₁₂` and `1` agree at `s = s₀ ≠ 0`, but their
conjugates differ for `n > 1`.

* `FourierPump.phase`: the phased argument; `mon_phase`, `absolute_phase`.
* `FourierPump.sum_roots`: the orthogonality of the `n`-th roots of unity.
* `FourierPump.eval_pump`: the evaluation identity at a finite place.
* `FourierPump.evalM_pump_eq`: two matrices with the same evaluations at all phased arguments, after
  relabelling, have Fourier conjugates with the same evaluation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FourierPump

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds FourierGates Arith Schanuel Window VolumeComparison Puiseux Matrix
open scoped Kronecker

variable {J K X : Type} [Field K] (js jc : J) (n d : ℕ) [NeZero n] [NeZero d]
  {W : Type} [NormedField W]

/-- A root of unity has norm one. -/
theorem norm_eq_one_of_pow_eq_one {ω : W} {m : ℕ} (hm : m ≠ 0) (h : ω ^ m = 1) : ‖ω‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg ω) hm).mp (by rw [← norm_pow, h, norm_one])

variable [DecidableEq J]

/-- **The phased argument** at a finite place: the sampling variable `js` multiplied by `ω ^ m`,
the cusp root `jc` by `θ ^ b`, the other variables unchanged. -/
def phase (ω θ : W) (z : J → W) (m : Fin n) (b : Fin d) : J → W := fun j =>
  z j * (if j = js then ω ^ (m : ℕ) else if j = jc then θ ^ (b : ℕ) else 1)

variable [Fintype J]

omit [NeZero n] [NeZero d] in
theorem mon_phase (hj : js ≠ jc) (ω θ : W) (z : J → W) (m : Fin n) (b : Fin d) (i : J → ℤ) :
    mon (phase js jc n d ω θ z m b) i =
      (ω ^ (m : ℕ)) ^ i js * ((θ ^ (b : ℕ)) ^ i jc * mon z i) := by
  have hc (j : J) : (z j * (if j = js then ω ^ (m : ℕ) else if j = jc then θ ^ (b : ℕ)
      else 1)) ^ i j = (if j = js then (ω ^ (m : ℕ)) ^ i js else 1) *
        ((if j = jc then (θ ^ (b : ℕ)) ^ i jc else 1) * z j ^ i j) := by
    by_cases h1 : j = js
    · subst h1; simp [hj, mul_zpow, mul_comm]
    · by_cases h2 : j = jc
      · subst h2; simp [h1, mul_zpow, mul_comm]
      · simp [h1, h2]
  simp only [mon, phase, hc, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
    ite_true]

omit [NeZero n] [NeZero d] in
/-- Absolute convergence is unchanged by phasing with roots of unity. -/
theorem absolute_phase (hj : js ≠ jc) {σ : K →+* W} {z : J → W} {f : Puiseux J K} {ω θ : W}
    (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) (m : Fin n) (b : Fin d) (ha : Absolute σ z f) :
    Absolute σ (phase js jc n d ω θ z m b) f := by
  have hω₀ : ω ≠ 0 := norm_ne_zero_iff.mp (hω.symm ▸ one_ne_zero)
  have hθ₀ : θ ≠ 0 := norm_ne_zero_iff.mp (hθ.symm ▸ one_ne_zero)
  constructor
  · intro i hi j hj'
    refine ha.regular i hi j ?_
    simp only [phase, mul_eq_zero] at hj'
    rcases hj' with h0 | h0
    · exact h0
    · split_ifs at h0 <;> simp [hω₀, hθ₀] at h0
  · refine ha.summable.congr fun i => ?_
    rw [term, term, mon_phase js jc n d hj]
    simp [hω, hθ]

omit [NeZero n] in
/-- **Orthogonality of the `n`-th roots of unity.** -/
theorem sum_roots {ω : W} (hω : IsPrimitiveRoot ω n) (t : ℤ) :
    ∑ m : Fin n, (ω ^ (m : ℕ)) ^ t = if (n : ℤ) ∣ t then (n : W) else 0 := by
  have hc (m : ℕ) : (ω ^ m) ^ t = (ω ^ t) ^ m := by
    rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
  simp only [hc]
  rw [Fin.sum_univ_eq_sum_range (fun m => (ω ^ t) ^ m) n]
  split_ifs with ht
  · rw [(hω.zpow_eq_one_iff_dvd t).mpr ht]
    simp
  · have hx : ω ^ t ≠ 1 := fun h => ht ((hω.zpow_eq_one_iff_dvd t).mp h)
    rw [geom_sum_eq hx, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
      hω.pow_eq_one, _root_.one_zpow, sub_self, zero_div]

open scoped Fin.CommRing in
/-- The shift of the sample index in `Pump.kick`, as a congruence of integers. -/
theorem sub_cast_eq_iff (l l' : Fin n) (t : ℤ) :
    l - (t : Fin n) = l' ↔ (n : ℤ) ∣ t - (((l : ℕ) : ℤ) - ((l' : ℕ) : ℤ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  let L : ZMod (k + 1) := l
  let L' : ZMod (k + 1) := l'
  change L - (t : ZMod (k + 1)) = L' ↔ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast, show ((l : ℕ) : ZMod (k + 1)) = L from ZMod.natCast_zmod_val L,
    show ((l' : ℕ) : ZMod (k + 1)) = L' from ZMod.natCast_zmod_val L']
  constructor
  · intro h
    rw [← h]
    ring
  · intro h
    linear_combination -h

variable [CompleteSpace W] [CharZero W] (ζ : K)

open scoped Fin.CommRing in
/-- **The evaluation of the Fourier conjugate at a finite place.** At an argument of absolute
convergence, the entry of the evaluation at `((l, b, x), (l', b', y))` vanishes for `b ≠ b'`, and is
otherwise the Fourier projection of the evaluations at the phased arguments onto the sampling
exponents `≡ l - l' (mod n)`. -/
theorem eval_pump (hj : js ≠ jc) {σ : K →+* W} {z : J → W} {M : Matrix X X (Puiseux J K)}
    {ω : W} (hω : IsPrimitiveRoot ω n) (hζ : IsPrimitiveRoot ζ d) (ha : AbsoluteM σ z M)
    (x y : Pump.Hub n d X) :
    evalM σ z (pump js jc ζ n d M) x y =
      if x.2.1 = y.2.1 then
        (n : W)⁻¹ * ∑ m : Fin n, (ω ^ (m : ℕ)) ^ (-(((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ))) *
          evalM σ (phase js jc n d ω (σ ζ) z m x.2.1) M x.2.2 y.2.2
      else 0 := by
  obtain ⟨l, b, x⟩ := x
  obtain ⟨l', b', y⟩ := y
  have hω₁ : ‖ω‖ = 1 := norm_eq_one_of_pow_eq_one (NeZero.ne n) hω.pow_eq_one
  have hθ₁ : ‖σ ζ‖ = 1 :=
    norm_eq_one_of_pow_eq_one (NeZero.ne d) (by rw [← map_pow, hζ.pow_eq_one, map_one])
  have hω₀ : ω ≠ 0 := hω.ne_zero (NeZero.ne n)
  have hterm (i : J → ℤ) : term σ z (pump js jc ζ n d M (l, b, x) (l', b', y)) i =
      (if l - ((i js : ℤ) : Fin n) = l' then 1 else 0) *
        ((if b = b' then (σ ζ ^ (b : ℕ)) ^ i jc else 0) * term σ z (M x y) i) := by
    simp [term, pump, Pump.kick, Pump.flag, diagonal_apply, apply_ite σ, mul_assoc]
  simp only [evalM_apply, eval]
  split_ifs with hb
  · subst hb
    have hs (m : Fin n) : Summable (fun i => term σ (phase js jc n d ω (σ ζ) z m b) (M x y) i) :=
      Summable.of_norm (absolute_phase js jc n d hj hω₁ hθ₁ m b (ha x y)).summable
    simp only [hterm, ite_true, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun m _ => (hs m).mul_left _, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    have hm (m : Fin n) : (ω ^ (m : ℕ)) ^ (-(((l : ℕ) : ℤ) - ((l' : ℕ) : ℤ))) *
        term σ (phase js jc n d ω (σ ζ) z m b) (M x y) i =
        (ω ^ (m : ℕ)) ^ (i js - (((l : ℕ) : ℤ) - ((l' : ℕ) : ℤ))) *
          ((σ ζ ^ (b : ℕ)) ^ i jc * term σ z (M x y) i) := by
      rw [term, term, mon_phase js jc n d hj, zpow_sub₀ (pow_ne_zero _ hω₀), _root_.zpow_neg]
      ring
    simp only [hm, ← Finset.sum_mul, sum_roots n hω, sub_cast_eq_iff]
    split_ifs
    · rw [← mul_assoc ((n : W)⁻¹), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
    · simp
  · simp [hterm, hb]

open scoped Fin.CommRing in
/-- **Equal evaluations at all phased arguments give equal evaluations of the Fourier
conjugates.** Two matrices of series, in possibly different variables and coefficient fields, whose
evaluations at every phased argument agree after relabelling the ports along `rel`, have Fourier
conjugates whose evaluations agree after relabelling the ports of the hub along `rel`. The phases
use one primitive `n`-th root `ω`; each side phases its cusp root by the image of its own primitive
`d`-th root. -/
theorem evalM_pump_eq {J' K' X' : Type} [Field K'] [DecidableEq J'] [Fintype J'] (js' jc' : J')
    (ζ' : K') (hj : js ≠ jc) (hj' : js' ≠ jc') {σ : K →+* W} {σ' : K' →+* W} {z : J → W}
    {z' : J' → W} {M : Matrix X X (Puiseux J K)} {M' : Matrix X' X' (Puiseux J' K')} {ω : W}
    (hω : IsPrimitiveRoot ω n) (hζ : IsPrimitiveRoot ζ d) (hζ' : IsPrimitiveRoot ζ' d)
    (ha : AbsoluteM σ z M) (ha' : AbsoluteM σ' z' M') (rel : X ≃ X')
    (h : ∀ m b, evalM σ (phase js jc n d ω (σ ζ) z m b) M =
      (evalM σ' (phase js' jc' n d ω (σ' ζ') z' m b) M').submatrix rel rel) :
    evalM σ z (pump js jc ζ n d M) =
      (evalM σ' z' (pump js' jc' ζ' n d M')).submatrix
        (Prod.map id (Prod.map id rel)) (Prod.map id (Prod.map id rel)) := by
  ext x y
  rw [Matrix.submatrix_apply, eval_pump js jc n d ζ hj hω hζ ha,
    eval_pump js' jc' n d ζ' hj' hω hζ' ha']
  simp only [Prod.map_fst, Prod.map_snd, id_eq]
  split_ifs
  · refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
    rw [h m x.2.1, Matrix.submatrix_apply]
  · rfl

end

end SectionConjecture.LogBound.FourierPump
