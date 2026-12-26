import SectionConjecture.LogBound.Coding.Motion

/-!
# The moving-endpoint input to the finite encoder

Pocode 85–188, equations (swA) and (swB). Clear coefficients after
expanding in the shutter coordinate. Keep its positive power separate from
the possibly high powers of time and preserve the shared factorial and
denominator coordinates through the finite response.
-/

namespace SectionConjecture.LogBound.Coding

noncomputable section

open OAI.Algebra MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {n : ℕ} (g : EncodingParameters) (D : ℕ)
  (p : MvPolynomial (Motion n) ℤ) (U f : MvPolynomial (Key n) ℚ)

/-- A single seed uses the given cleared polynomial in w, time and the
constant jet variables, with the same factorial and solvent as the encoder. -/
def motionSeed : IntegerEncodingPolynomial n :=
  monomial g.core (g.tune : ℤ) * (implant .c (g.solvent D) * rename motionPort p)

/-- The degree budget for each coordinate before compression. Only the
payload coordinates may grow with the arc cutoff. -/
def motionRates (R : ℕ) (U f : MvPolynomial (Key n) ℚ) : ThetaLimit n → ℕ
  | .u => 1
  | .j => R
  | .b | .v => 0
  | .w => (switchAt U (switchPoly R)).totalDegree
  | .c => R + 1
  | .x _ | .t => (change R U f).totalDegree

variable {g D p U f}

/-- The positive shutter degree and the ramp and factorial degrees are
uniform over every monomial of the input. -/
theorem motion_shape (hR : 0 < g.R)
    (hp : map (algebraMap ℤ ℚ) p = C (D : ℚ) * change g.R U f)
    {m : Exponent n} (hm : m ∈ (motionSeed g D p).support) :
    m .u = 1 ∧ m .j = g.R ∧ m .b = 0 ∧ m .v = 0 ∧ 0 < m .w ∧
      ∀ q, m q ≤ motionRates g.R U f q := by
  obtain ⟨_, hcore, _, hw, rfl⟩ := mem_support_mul hm
  obtain ⟨_, hc, a, ha, rfl⟩ := mem_support_mul hw
  obtain ⟨i, hi, _, rfl⟩ := implant_support hc
  rw [eq_of_mem_support_monomial hcore]
  obtain ⟨hpos, hw, hdeg, hoff⟩ := motion_support hR hp ha
  have hquiet : ∀ q : ThetaLimit n, q = .u ∨ q = .j ∨ q = .b ∨ q = .v ∨ q = .c → a q = 0 := by
    intro q hq
    apply hoff
    rintro ⟨(_|_|_), rfl⟩ <;> simp [motionPort, port] at hq
  have hc' : i ≤ g.R + 1 := by
    have hb := hi.trans (solvent_degree g D)
    split at hb <;> omega
  have h1 := hquiet .u (by simp)
  have h2 := hquiet .j (by simp)
  have h3 := hquiet .b (by simp)
  have h4 := hquiet .v (by simp)
  have h5 := hquiet .c (by simp)
  simp only [core, Finsupp.add_apply]
  refine ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simpa using hpos, ?_⟩
  intro q
  cases q <;> simp [motionRates, h1, h2, h3, h4, h5, hw, hc', hdeg]

/-- Coefficient norm of the cleared motion seed. The switch has already
been incorporated in the rational payload when clearing by D. -/
theorem motion_norm (he : g.e = true)
    (hp : map (algebraMap ℤ ℚ) p = C (D : ℚ) * change g.R U f) :
    ‖motionSeed g D p‖ ≤ g.tune * ((1 + g.R * (1 + (D : ℝ)) ^ g.R) *
      (D * ‖change g.R U f‖)) := by
  have hs := solvent_norm g D
  rw [show g.divisor D = D by simp [divisor, he]] at hs
  refine norm_mul_le_of_le ?_ (norm_mul_le_of_le ((norm_implant ..).trans hs)
    ((norm_rename_le ..).trans ?_))
  · simp [norm_monomial]
  rw [← MvPolynomial.norm_map (φ := algebraMap ℤ ℚ) (by simp) p, hp]
  exact norm_mul_le_of_le (by rw [norm_C, ← Rat.norm_cast_real, Rat.cast_natCast, norm_natCast])
    le_rfl

/-- Sufficient size conditions for the finite response. The numerical
price B also controls the sharper binary degree after compression. -/
structure MotionBounds (g : EncodingParameters) (D : ℕ) (U f : MvPolynomial (Key n) ℚ)
    (B : ℝ) : Prop extends g.Funded n where
  extra : g.e = true
  room (q) : ((motionRates g.R U f q + if q = .b then 2 * g.N else 0 : ℕ) : ℝ) ≤
    Calibration.band true g.k g.a q
  norm : g.tune * ((1 + g.R * (1 + (D : ℝ)) ^ g.R) * (D * ‖change g.R U f‖)) ≤ Real.exp B
  bits : Real.exp B < 2 ^ g.N

variable {B : ℝ}

/-- The actual cleared input satisfies all the encoder restrictions,
including the unused shutter coordinate. -/
theorem MotionBounds.ready (h : MotionBounds g D U f B)
    (hp : map (algebraMap ℤ ℚ) p = C (D : ℚ) * change g.R U f) :
    g.Ready 1 (motionSeed g D p) := by
  refine ⟨fun m hm => ?_, ((motion_norm h.extra hp).trans h.norm).trans_lt h.bits⟩
  obtain ⟨hu, hj, _, hv, hw, hq⟩ := motion_shape (h.r_pos.trans_le h.r_le) hp hm
  refine ⟨by omega, hu.ge, hu.le.trans (cutoff_pos h.mild), ?_, ?_, hj.ge, fun q => ?_⟩
  · simpa [seat, h.extra] using hw
  · simpa [seat, h.extra] using hv
  rw [hu, Nat.cast_one, mul_one, h.extra]
  exact (Nat.cast_le.mpr (Nat.add_le_add_right (hq q) _)).trans (h.room q)

/-- Simultaneously transmit the full response and bound each individual
exponent by the prescribed multiple of the ramp degree. -/
theorem MotionBounds.encode (h : MotionBounds g D U f B)
    (hp : map (algebraMap ℤ ℚ) p = C (D : ℚ) * change g.R U f) :
    ∃ u, g.Encodes (g.bill n) (motionSeed g D p) u ∧ ∀ m ∈ u.support,
      (m .b : ℝ) ≤ 2 * (max B (correction g n) / Real.log 2 + 1) * m .u ∧
      ∀ q, q ≠ .b → m q ≤ motionRates g.R U f q * m .u := by
  refine encode_price h.toFunded (h.ready hp) ((motion_norm h.extra hp).trans h.norm)
    (fun m hm => (motion_shape (h.r_pos.trans_le h.r_le) hp hm).2.2.1) ?_
  intro m hm q _
  obtain ⟨hu, _, _, _, _, hq⟩ := motion_shape (h.r_pos.trans_le h.r_le) hp hm
  simpa only [hu, mul_one] using hq q

end
end SectionConjecture.LogBound.Coding
