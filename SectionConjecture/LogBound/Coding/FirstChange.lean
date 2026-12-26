import OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.PolynomialEncoding
import SectionConjecture.LogBound.Coding.Switch

/-!
# The first correction as an input to the finite digit identity

Section 18, `manuscript/pocode.tex` lines 85–117, 135–175. The first change
uses the multiplier `-C_R(w₀, -1)`. The finite encoder works on its full
polynomial. Only at the endpoints do we compare it with the selector of
`EncodingParameters.seed`.
-/

namespace SectionConjecture.LogBound.Coding

noncomputable section

open OAI.Algebra MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters

/-- The polynomial part of (swA) in the moving coordinate. -/
def firstSwitch (R : ℕ) : UnivariateIntegerPolynomial :=
  -bind₁ (fun j : Fin 2 => if j = 0 then X () else -1) (switchPoly R)

variable {R : ℕ} {A : Type} [CommRing A]

/-- Every monomial of the correction has positive moving degree. -/
theorem firstSwitch_dvd (hR : 1 ≤ R) :
    X () * (X () - 2) ^ R ∣ firstSwitch R := by
  unfold firstSwitch
  rw [dvd_neg]
  have h := map_dvd (bind₁ (R := ℤ) (fun j : Fin 2 => if j = 0 then X () else -1))
    (switch_degree_and_dvd hR).2
  simpa only [map_mul, map_pow, map_sub, map_add, map_one, bind₁_X_right, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide, ← sub_eq_add_neg, sub_sub, one_add_one_eq_two] using h

/-- The minus sign in (swA) cancels the odd power of `-1` at the final endpoint. -/
theorem firstSwitch_congr (hR : 1 ≤ R) :
    (X () - 1) ^ R ∣ firstSwitch R - 1 := by
  have h := map_dvd (bind₁ (R := ℤ) (fun j : Fin 2 => if j = 0 then X () else -1))
    (switch_congr hR)
  have ho : Odd (2 * R - 1) := ⟨R - 1, by omega⟩
  simp only [map_pow, map_sub, map_one, bind₁_X_right, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide, ho.neg_one_pow, sub_neg_eq_add] at h
  rw [firstSwitch, neg_sub_left, add_comm]
  exact dvd_neg.mpr h

/-- The two endpoint values in rings with nilpotents, hence also on jets. -/
theorem firstSwitch_eval (hR : 1 ≤ R) {on : Bool} {x : A}
    (hx : ((if on then 1 else 2) - x) ^ R = 0) :
    aevalUnivariate x (firstSwitch R) = if on then 1 else 0 := by
  cases on
  · have h := map_dvd (aevalUnivariate x) (firstSwitch_dvd hR)
    change (2 - x) ^ R = 0 at hx
    rw [map_mul, map_pow, map_sub, aevalUnivariate_X, map_ofNat, ← neg_sub,
      neg_pow, hx, mul_zero, mul_zero, zero_dvd_iff] at h
    exact h
  · have h := map_dvd (aevalUnivariate x) (firstSwitch_congr hR)
    change (1 - x) ^ R = 0 at hx
    rw [map_pow, map_sub, aevalUnivariate_X, map_one, ← neg_sub, neg_pow, hx,
      mul_zero, map_sub, map_one, zero_dvd_iff, sub_eq_zero] at h
    exact h

variable {n : ℕ} {g : EncodingParameters} {D : ℕ}
    {p : MvPolynomial (Key n) ℤ} {f : MvPolynomial (Key n) ℚ}

/-- The normalized numerator with the reciprocal gadget and the first correction. -/
def firstSeed (g : EncodingParameters) (D : ℕ) (p : MvPolynomial (Key n) ℤ) :
    IntegerEncodingPolynomial n :=
  monomial g.core (g.tune : ℤ) * implant .w (firstSwitch g.R) *
    (implant .c (g.solvent D) * rename port p)

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-- Input budgets for the first change, before the finite digit identity.
As in OAI's `AdmissibleJetPolynomial`, the numerator is cleared by `D`.
Here the shutter has degree at most `3R-1` and its own (fixed) norm. -/
structure FirstBounds (g : EncodingParameters) (D : ℕ) (f : MvPolynomial (Key n) ℚ) : Prop
    extends g.Funded n where
  cleared : ∃ p : MvPolynomial (Key n) ℤ, map (algebraMap ℤ ℚ) p = C (D : ℚ) * f
  wide : ↑(f.totalDegree + (3 * g.R - 1) + 2 * g.N + 1) ≤ g.k ^ spanPower true g.a
  jwide : g.R ≤ g.k ^ (20 * g.a)
  cwide : (1 + g.R : ℝ) ≤ g.k ^ (g.a / 8)
  affordable : g.tune * ‖firstSwitch g.R‖ *
    ((1 + g.R * (1 + (D : ℝ)) ^ g.R) * (D * ‖f‖)) < 2 ^ g.N

private theorem firstSwitch_degree (hR : 1 ≤ R) :
    (firstSwitch R).totalDegree ≤ 3 * R - 1 := by
  rw [firstSwitch, totalDegree_neg]
  refine (totalDegree_bind₁_le (n := 1) ?_ _).trans ?_
  · intro j
    split <;> simp
  · rw [mul_one]
    exact (switch_degree_and_dvd hR).1

/-- The bounds on the arc input suffice to invoke the existing finite encoder. -/
theorem FirstBounds.ready (h : FirstBounds g D f) (he : g.e = true)
    (hp : map (algebraMap ℤ ℚ) p = C (D : ℚ) * f) :
    g.Ready 1 (firstSeed g D p) := by
  have hd : g.divisor D = D := by simp [divisor, he]
  have hR : 1 ≤ g.R := h.r_pos.trans_le h.r_le
  constructor
  · intro m hm
    obtain ⟨_, hu, _, hv, rfl⟩ := mem_support_mul hm
    obtain ⟨d, hcore, _, hw, rfl⟩ := mem_support_mul hu
    obtain ⟨_, hc, a, ha, rfl⟩ := mem_support_mul hv
    obtain ⟨i, hi, his, rfl⟩ := implant_support hw
    obtain ⟨b, hb, -, rfl⟩ := implant_support hc
    have hpos : i ≠ 0 := by
      rintro rfl
      rw [Finsupp.single_zero, mem_support_iff] at his
      obtain ⟨u, heq⟩ := firstSwitch_dvd hR
      apply his
      change constantCoeff (firstSwitch g.R) = 0
      simp [heq]
    have hu0 : a .u = 0 := payload_zero ha (by rintro ⟨_|_, h⟩ <;> cases h)
    have hc0 : a .c = 0 := payload_zero ha (by rintro ⟨_|_, h⟩ <;> cases h)
    have hj0 : a .j = 0 := payload_zero ha (by rintro ⟨_|_, h⟩ <;> cases h)
    have hv0 : a .v = 0 := payload_zero ha (by rintro ⟨_|_, h⟩ <;> cases h)
    rw [eq_of_mem_support_monomial hcore]
    constructor
    · simp [core, hu0]
    · simp [core, hu0]
    · simpa [core, hu0] using (show 1 ≤ g.K from cutoff_pos h.mild)
    · simp [he, seat, core]
      omega
    · simp [he, seat, core, hv0]
    · simp [core, hj0]
    · intro q
      have hdeg := hi.trans (firstSwitch_degree hR)
      have hq := payload_bound (g := g) (D := D) (f := f) (by rwa [hd]) ha q
      by_cases hqc : q = .c
      · have hb' := hb.trans (solvent_degree g D)
        simpa [hqc, he, Calibration.band, core, hu0, hc0] using
          (Nat.cast_le.mpr (show b ≤ 1 + g.R by simpa [he] using hb')).trans
            (by push_cast; exact h.cwide : ((1 + g.R : ℕ) : ℝ) ≤ _)
      by_cases hqj : q = .j
      · simpa [hqj, he, Calibration.band, core, hu0, hj0] using h.jwide
      rw [g.band_main hqc hqj, he]
      simp only [Finsupp.add_apply, core, Finsupp.single_apply, hu0, ↓reduceIte,
        Ne.symm hqc, Ne.symm hqj]
      simp only [reduceCtorEq, ↓reduceIte, zero_add, add_zero, Nat.cast_one, mul_one]
      apply le_trans (Nat.cast_le.mpr _) h.wide
      split_ifs <;> omega
  · apply lt_of_le_of_lt _ h.affordable
    have hs := solvent_norm g D
    rw [hd] at hs
    refine norm_mul_le_of_le (norm_mul_le_of_le ?_ (norm_implant ..))
      (norm_mul_le_of_le ((norm_implant ..).trans hs) ((norm_rename_le ..).trans ?_))
    · simp [norm_monomial]
    rw [← MvPolynomial.norm_map (φ := algebraMap ℤ ℚ) (by simp) p, hp]
    exact norm_mul_le_of_le
      (by rw [norm_C, ← Rat.norm_cast_real, Rat.cast_natCast, norm_natCast]) le_rfl

/-- Finite digit transmission for (swA). The first conclusion retains the full response
along the motion. The second gives the prescribed truncated arc input at 1 and zero at 2. -/
theorem first_transmit (hg : g.Funded n) (he : g.e = true)
    (hp : map (algebraMap ℤ ℚ) p = C (D : ℚ) * f)
    (hr : g.Ready 1 (firstSeed g D p)) :
    ∃ r, g.Encodes (g.bill n) (firstSeed g D p) r ∧ g.RealizesTruncatedResponse D f r := by
  obtain ⟨r, h⟩ := EncodingParameters.encode hg hr
  refine ⟨r, h, h.pass, h.cost, ?_⟩
  intro A _ _ on x flat
  have hs : seat (n := n) g.e = .w := by simp [seat, he]
  have hv : aeval x (firstSeed g D p) = aeval x (g.seed D p) := by
    simp only [firstSeed, seed, map_mul, aeval_implant, ← hs, flat.eval_selectorPolynomial,
      firstSwitch_eval (hg.r_pos.trans_le hg.r_le) flat.shutter]
  rw [h.pay x flat.binary flat.crown, hv]
  exact seed_eval (by simpa [divisor, he] using hp) hg.r_le flat

end
end SectionConjecture.LogBound.Coding
