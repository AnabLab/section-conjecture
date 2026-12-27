import SectionConjecture.LogBound.Coding.MotionMultiplier

/-!
# Finite transmission of the second change

Pocode 85–188, in particular (swB). Use the chosen fixed integer a for
both switches. The new response vanishes on the full middle jet and
passes the truncated quotient times the prescribed signed power at 1.
All support estimates hold for the same output polynomial, including
the binary exponent estimate of Proof-UniversalPrices §3.
-/

namespace SectionConjecture.LogBound.Coding

noncomputable section

open MvPolynomial Real
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {n : ℕ} {g : EncodingParameters} {D a : ℕ} {U f : MvPolynomial (Key n) ℚ}
  {s : MvPolynomial (Motion n) ℤ} {q : MvPolynomial (Key n) ℤ} {L : ℝ}

/-- Transmit the switched polynomial after the two clearings. The fixed
integer is already in s. The only denominator coordinate required is
the one for D. -/
theorem transmit_motion (hg : g.Funded n) (he : g.e = true) (hD : 0 < D)
    (hs : map (algebraMap ℤ ℚ) s = C (a : ℚ) * -switchAt U (switchPoly g.R))
    (hq : map (algebraMap ℤ ℚ) q = C (D : ℚ) * f) (hf : D * ‖f‖ ≤ exp L)
    (hj : g.R ≤ g.k ^ (20 * g.a))
    (hc : (g.R : ℝ) + 1 ≤ g.k ^ (g.a / 8))
    (hw : ((switchAt U (switchPoly g.R)).totalDegree + f.totalDegree + 2 * g.N + 1 : ℕ) ≤
      g.k ^ spanPower true g.a)
    (hB : exp (motionPrice g s D L) < 2 ^ g.N) :
    ∃ u, g.Encodes (g.bill n) (motionSeed g D (s * rename some q)) u ∧
      (∀ m ∈ u.support,
        (m .b : ℝ) ≤ 2 * (max (motionPrice g s D L) (correction g n) / log 2 + 1) * m .u ∧
        m .c ≤ (g.R + 1) * m .u ∧ m .j ≤ g.R * m .u ∧
        m .w ≤ (switchAt U (switchPoly g.R)).totalDegree * m .u ∧
        m .t ≤ ((switchAt U (switchPoly g.R)).totalDegree + f.totalDegree) * m .u ∧
        ∀ i, m (.x i) ≤ ((switchAt U (switchPoly g.R)).totalDegree + f.totalDegree) * m .u) ∧
      ∀ {A : Type} [CommRing A] [Algebra ℚ A] (x : ThetaLimit n → A),
        (2 - x .b) ^ g.R = 0 → (x .j - g.H) ^ g.R = 0 → (1 - D * x .c) ^ g.R = 0 →
        let y := aeval (x ∘ port) U
        let z := (g.r - 1).factorial * response x g.r g.K u
        ((x .w - 1 + y) ^ g.R = 0 → z = 0) ∧
        ((x .w - 1) ^ g.R = 0 → z =
          g.R.factorial * x .u * x .j ^ g.R *
            (-(y ^ (2 * g.R - 1)) * (a * aeval (x ∘ port) f))) := by
  have h : MotionBounds g D U (C (a : ℚ) * f) (motionPrice g s D L) :=
    ⟨hg, he, motion_room hj hc hw, motionPrice_bound hD hs hf, hB⟩
  have hp := clear_motion hs hq
  obtain ⟨u, hu, hbounds⟩ := h.encode hp
  refine ⟨u, hu, fun m hm => ?_, ?_⟩
  · obtain ⟨hb, hr⟩ := hbounds m hm
    have hd := motion_degree (a := a) g.R U f
    exact ⟨hb, hr .c (by simp), hr .j (by simp), hr .w (by simp),
      (hr .t (by simp)).trans (Nat.mul_le_mul_right _ hd),
      fun i => (hr (.x i) (by simp)).trans (Nat.mul_le_mul_right _ hd)⟩
  · intro A _ _ x hb hj hc
    simpa only [map_mul, aeval_C, map_natCast] using motion_jets x h hp hu hb hj hc

/-- Substitute the constant jet for θ in the second switch. -/
def difference (fixed : MvPolynomial (Key n) ℚ) : MvPolynomial (Key n) ℚ :=
  X none - fixed

/-- Equation (swB) for a prescribed constant jet of θ. The equality at
the moving endpoint is an equality of whole jets, including directions
transverse to the endpoint graph. -/
theorem second_change {A : Type} [CommRing A] [Algebra ℚ A] {fixed : MvPolynomial (Key n) ℚ}
    (x : ThetaLimit n → A) {θ : A} (hθ : aeval (x ∘ port) fixed = θ)
    {z : A} {R : ℕ}
    (h : let y := aeval (x ∘ port) (difference fixed)
         ((x .w - 1 + y) ^ R = 0 → z = 0) ∧
         ((x .w - 1) ^ R = 0 → z =
           R.factorial * x .u * x .j ^ R * (-(y ^ (2 * R - 1)) * (a * aeval (x ∘ port) f)))) :
    ((x .w - (1 + θ - x .t)) ^ R = 0 → z = 0) ∧
    ((x .w - 1) ^ R = 0 → z =
      R.factorial * x .u * x .j ^ R * (-((x .t - θ) ^ (2 * R - 1)) * (a * aeval (x ∘ port) f))) := by
  have he : aeval (x ∘ port) (difference fixed) = x .t - θ := by
    rw [difference, map_sub, hθ, aeval_X]
    rfl
  rw [show x .w - (1 + θ - x .t) = x .w - 1 + (x .t - θ) by ring]
  simpa only [he] using h

/-- For (swA) choose the constant difference -1. The odd power cancels
the minus sign at the final endpoint. This uses the identical normalization
as (swB), including a when the two changes share their fixed multiplier. -/
theorem first_change {A : Type} [CommRing A] [Algebra ℚ A]
    (x : ThetaLimit n → A) {z : A} {R : ℕ} (hR : 1 ≤ R)
    (h : let y := aeval (x ∘ port) (-1 : MvPolynomial (Key n) ℚ)
         ((x .w - 1 + y) ^ R = 0 → z = 0) ∧
         ((x .w - 1) ^ R = 0 → z =
           R.factorial * x .u * x .j ^ R * (-(y ^ (2 * R - 1)) * (a * aeval (x ∘ port) f)))) :
    ((x .w - 2) ^ R = 0 → z = 0) ∧
    ((x .w - 1) ^ R = 0 → z = R.factorial * x .u * x .j ^ R * (a * aeval (x ∘ port) f)) := by
  have ho : Odd (2 * R - 1) := ⟨R - 1, by omega⟩
  simpa only [map_neg, map_one, ho.neg_one_pow, neg_neg, one_mul, ← sub_eq_add_neg,
    sub_sub, one_add_one_eq_two] using h

end
end SectionConjecture.LogBound.Coding
