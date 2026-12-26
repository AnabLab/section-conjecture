import SectionConjecture.LogBound.Coding.MotionSeed

/-!
# The two jets of the moving-endpoint response

Pocode 85–122. At the middle value the added response is zero as an
operator on the whole jet. At the endpoint it is the truncated quotient
multiplied by the negative odd power of the original difference. All
statements apply in any commutative rational algebra, so neither time nor
the shutter has to be a scalar.
-/

namespace SectionConjecture.LogBound.Coding

noncomputable section

open OAI.Algebra MvPolynomial
open OAI.NumberTheory.Transcendence PadicSchanuel Encoding EncodingParameters PolyAction

variable {n : ℕ} {g : EncodingParameters} {D : ℕ} {p : MvPolynomial (Motion n) ℤ}
  {U f : MvPolynomial (Key n) ℚ} {B : ℝ} {u : IntegerEncodingPolynomial n}
  {A : Type} [CommRing A] [Algebra ℚ A] (x : ThetaLimit n → A)

/-- The exact normalization of the moving response, at every shutter
value, with the binary, factorial and denominator coordinates flat. -/
theorem motion_response (h : MotionBounds g D U f B)
    (hp : map (algebraMap ℤ ℚ) p = C (D : ℚ) * change g.R U f)
    (hu : g.Encodes (g.bill n) (motionSeed g D p) u)
    (hb : (2 - x .b) ^ g.R = 0) (hj : (x .j - g.H) ^ g.R = 0)
    (hc : (1 - D * x .c) ^ g.R = 0) :
    (g.r - 1).factorial * response x g.r g.K u =
      g.R.factorial * x .u * x .j ^ g.R * aeval (x ∘ motionPort) (change g.R U f) := by
  have hfac : ((g.r - 1).factorial : A) * g.tune = g.R.factorial := by
    rw [tune, ← Nat.cast_mul]
    exact congrArg Nat.cast (Nat.mul_div_cancel'
      (Nat.factorial_dvd_factorial ((Nat.sub_le g.r 1).trans h.r_le)))
  have he : aeval (x ∘ motionPort) p =
      D * aeval (x ∘ motionPort) (change g.R U f) := by
    rw [← aeval_map_algebraMap ℚ, hp, map_mul, aeval_C, map_natCast]
  have hs : aevalUnivariate (x .c) (g.solvent D) * D = 1 := by
    rw [solvent, ite_eq_left h.extra, mul_comm, aeval_reciprocalPolynomial hc]
  rw [hu.pay x hb hj, motionSeed, map_mul, map_mul, aeval_rename, aeval_implant, he,
    ← mul_assoc (aevalUnivariate (x .c) _), hs, one_mul, aeval_term, Int.cast_natCast,
    core, monoEval_add, monoEval_single, monoEval_single, pow_one]
  simp only [← mul_assoc, hfac]

/-- The fixed algebraic polynomial U can be specialized to the difference
between t and the constant jet for θ. The hypotheses allow nilpotent
changes of w, including changes independent of t. -/
theorem motion_jets (h : MotionBounds g D U f B)
    (hp : map (algebraMap ℤ ℚ) p = C (D : ℚ) * change g.R U f)
    (hu : g.Encodes (g.bill n) (motionSeed g D p) u)
    (hb : (2 - x .b) ^ g.R = 0) (hj : (x .j - g.H) ^ g.R = 0)
    (hc : (1 - D * x .c) ^ g.R = 0) :
    let y := aeval (x ∘ port) U
    let z := (g.r - 1).factorial * response x g.r g.K u
    ((x .w - 1 + y) ^ g.R = 0 → z = 0) ∧
    ((x .w - 1) ^ g.R = 0 →
      z = g.R.factorial * x .u * x .j ^ g.R * (-(y ^ (2 * g.R - 1)) * aeval (x ∘ port) f)) := by
  obtain ⟨hmid, hend⟩ := change_eval U f (h.r_pos.trans_le h.r_le) (x ∘ motionPort)
  dsimp only
  rw [motion_response x h hp hu hb hj hc]
  constructor
  · intro h₀
    rw [hmid h₀, mul_zero]
  · intro h₁
    rw [hend h₁]
    rfl

end
end SectionConjecture.LogBound.Coding
