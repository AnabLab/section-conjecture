import SectionConjecture.LogBound.Coding.ArcFunding

/-!
# Uniform finite transmission of the two extra changes

Pocode 85–188 and Proof-UniversalPrices §3. Use a single threshold
in k for all input polynomials of the stated price. The cutoff,
the polynomial norm, the coordinatewise degrees and the two
identities in the jet algebra are for the same output.
-/

namespace SectionConjecture.LogBound.Coding.code

noncomputable section

open Real Filter Scales PriceBounds MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (B : Band) (r R n : ℕ) (c : ℝ) {k : ℝ}

/-- The price of binary powers per unit of ramp numerator. -/
def binaryFactor (R : ℕ) (c : ℝ) : ℝ := 2 * (arcFactor R c / log 2 + 1)

theorem binary_bound (hc : 0 ≤ c) (hk : 1 ≤ k) {M A : ℝ} (hM : M ≤ arcFactor R c * ramp B k)
    (hA : A ≤ k ^ (5 * B.upper)) :
    2 * (max M A / log 2 + 1) ≤ binaryFactor R c * ramp B k := by
  have hp := ramp_one B hk
  have ha := hA.trans (rpow_le_rpow_of_exponent_le hk (arc_pitch B).1)
  have hle := max_le hM (ha.trans (le_mul_of_one_le_left (zero_le_one.trans hp)
    (arcFactor_one R c hc)))
  unfold binaryFactor
  rw [mul_assoc, add_mul, one_mul, div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hle
    (log_pos one_lt_two).le) hp) (by norm_num)

/-- Supply the encoder hypotheses at the cutoff of the manuscript.
The size hypotheses are on the cleared integral switch, the common
denominator and the rational payload. The order r and the factorial
order R can be fixed before choosing the polynomial, even when the
latter depends on the division point at k. -/
theorem transmit_arc (hr : 0 < r) (hR : r ≤ R) (hc : 0 ≤ c) :
    ∀ᶠ k : ℝ in atTop,
      let g := code B true r R k
      ∀ {D a : ℕ} {U f : MvPolynomial (Key n) ℚ} {s : MvPolynomial (Motion n) ℤ}
        {q : MvPolynomial (Key n) ℤ} {L : ℝ},
      0 < D → map (algebraMap ℤ ℚ) s = C (a : ℚ) * -switchAt U (switchPoly R) →
      map (algebraMap ℤ ℚ) q = C (D : ℚ) * f → D * ‖f‖ ≤ exp L →
      log (1 + ‖s‖) ≤ c * ramp B k → log D ≤ c * ramp B k → L ≤ c * ramp B k →
      (((switchAt U (switchPoly R)).totalDegree + f.totalDegree : ℕ) : ℝ) ≤ c * ramp B k →
      ∃ u, g.Encodes (g.bill n) (motionSeed g D (s * rename some q)) u ∧
        ‖u‖ ≤ k ^ (5 + feeDegree n R) ∧
        (∀ m ∈ u.support, 0 < m .u ∧ m .u ≤ ⌈k ^ (4 * B.upper)⌉₊ ∧
          0 < m .w ∧ m .v = 0 ∧
          (m .b : ℝ) ≤ binaryFactor R c * ramp B k * m .u ∧
          m .c ≤ (R + 1) * m .u ∧ m .j ≤ R * m .u ∧
          m .w ≤ (switchAt U (switchPoly R)).totalDegree * m .u ∧
          (m .t : ℝ) ≤ c * ramp B k * m .u ∧ ∀ i, (m (.x i) : ℝ) ≤ c * ramp B k * m .u) ∧
        ∀ {A : Type} [CommRing A] [Algebra ℚ A] (x : ThetaLimit n → A),
          (2 - x .b) ^ R = 0 → (x .j - g.H) ^ R = 0 → (1 - D * x .c) ^ R = 0 →
          let y := aeval (x ∘ port) U
          let z := (r - 1).factorial * response x r g.K u
          ((x .w - 1 + y) ^ R = 0 → z = 0) ∧
          ((x .w - 1) ^ R = 0 → z =
            R.factorial * x .u * x .j ^ R * (-(y ^ (2 * R - 1)) * (a * aeval (x ∘ port) f))) := by
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop (R : ℝ),
    funded B true r R n hr hR, correction_small B true r R n (hr.trans_le hR),
    fixed_room B r R true, arc_room B r R c hc,
    enough_bits B true r R (arc_pitch B).2.1 (arcFactor R c)] with k hk hRk hg ha hfix hw hbits
  intro g D a U f s q L hD hs hq hf hsize hden hL hdeg
  have hk1 : 1 ≤ k := by linarith
  have hm := arc_price B r R n c hk1 hsize hden hL
  obtain ⟨u, hu, he, hj⟩ := transmit_motion hg rfl hD hs hq hf hfix.1 hfix.2
    (hw _ hdeg) (hbits _ hm)
  refine ⟨u, hu, hu.cost.trans (bill_le B true r R n hk hRk), fun m h => ?_, hj⟩
  have hp := hu.pass m h
  obtain ⟨hb, hc', hj', hw', ht, hx⟩ := he m h
  have hu' := cutoff_eq B true r R (zero_le_one.trans hk1)
  have hscale {v : ℕ} (hv : v ≤ ((switchAt U (switchPoly R)).totalDegree + f.totalDegree) * m .u) :
      (v : ℝ) ≤ c * ramp B k * m .u := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hdeg (Nat.cast_nonneg _))
    exact_mod_cast hv
  exact ⟨hp.ok.pos, hp.short.trans_eq hu', hp.ok.active, hp.ok.independent,
    hb.trans (mul_le_mul_of_nonneg_right (binary_bound B R c hc hk1 hm ha) (Nat.cast_nonneg _)),
    hc', hj', hw', hscale ht, fun i => hscale (hx i)⟩

end
end SectionConjecture.LogBound.Coding.code
