import SectionConjecture.LogBound.Coding.SharedFunding

/-!
# Shared transmission at the common cutoff

Pocode 148–201. The shared multiplier includes the fixed clearing
integer. Take its integral representative as input. This keeps the
moving denominator out of the coefficients of every shared operation.
-/

namespace SectionConjecture.LogBound.Coding.code

noncomputable section

open Real Filter Scales PriceBounds MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (B : Band) (r R n : ℕ)

/-- Uniform finite code of the shared terms. The input polynomial
bounds are imposed before choosing the receiver or varying the
two final coordinates. The binary degree uses the ordinary price.
The powers of the input variables cost only the input degree. -/
theorem transmit_shared (hr : 0 < r) (hR : r ≤ R) :
    ∀ᶠ k : ℝ in atTop,
      let g := code B false r R k
      ∀ {p : MvPolynomial (Key n) ℤ} {f : MvPolynomial (Key n) ℚ},
      map (algebraMap ℤ ℚ) p = f → (f.totalDegree : ℝ) ≤ k ^ B.τ₁ → ‖f‖ ≤ exp (k ^ B.τ₁) →
      ∃ u, g.Encodes (g.bill n) (g.seed 1 p) u ∧ ‖u‖ ≤ k ^ (5 + feeDegree n R) ∧
        (∀ m ∈ u.support, 0 < m .u ∧ m .u ≤ ⌈k ^ (4 * B.upper)⌉₊ ∧
          m .c = 0 ∧ m .w = 0 ∧
          (m .b : ℝ) ≤ ordinary B k * m .u ∧ m .j ≤ R * m .u ∧
          m .t ≤ f.totalDegree * m .u ∧ ∀ i, m (.x i) ≤ f.totalDegree * m .u) ∧
        ∀ {A : Type} [CommRing A] [Algebra ℚ A] (x : ThetaLimit n → A),
          (2 - x .b) ^ R = 0 → (x .j - g.H) ^ R = 0 → x .v = 1 →
          (r - 1).factorial * response x r g.K u =
            R.factorial * x .u * x .j ^ R * aeval (x ∘ port) f := by
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop (R : ℝ),
    funded B false r R n hr hR, correction_small B false r R n (hr.trans_le hR),
    fixed_room B r R false, shared_room B r R, shared_price B r R n, shared_binary B,
    enough_bits B false r R (shared_pitch B).2.1 2] with k hk hRk hg ha hfix hw hcost hb hbits
  intro g p f hp hd hf
  have hp' : map (algebraMap ℤ ℚ) p = C (g.divisor 1 : ℚ) * f := by
    rw [hp]
    simp [g, code, divisor]
  have h : g.AdmissibleJetPolynomial 1 f := by
    refine ⟨hg, ⟨p, hp'⟩, hw _ hd, hfix.1, ?_, (hcost f hf).trans_lt (hbits _ le_rfl)⟩
    rw [add_comm]
    exact hfix.2
  obtain ⟨u, hu, he⟩ := shared_encode h rfl hp' (hcost f hf)
  have hz : ∀ m ∈ u.support, m .c = 0 ∧ m .w = 0 := by
    intro m hm
    have ht := (he m hm).2
    exact ⟨by simpa [sharedRates] using ht .c (by simp),
      by simpa [sharedRates] using ht .w (by simp)⟩
  refine ⟨u, hu, hu.cost.trans (bill_le B false r R n hk hRk), fun m hm => ?_, ?_⟩
  · have hpass := hu.pass m hm
    have hscale := cutoff_eq B false r R (show 0 ≤ k by linarith)
    obtain ⟨hbin, hq⟩ := he m hm
    exact ⟨hpass.ok.pos, hpass.short.trans_eq hscale, (hz m hm).1, (hz m hm).2,
      hbin.trans (mul_le_mul_of_nonneg_right (hb _ ha) (Nat.cast_nonneg _)),
      hq .j (by simp), hq .t (by simp), fun i => hq (.x i) (by simp)⟩
  · intro A _ _ x hbin hj hv
    exact shared_response h rfl hp' hu hz hbin hj hv

end
end SectionConjecture.LogBound.Coding.code
