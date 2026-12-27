import SectionConjecture.LogBound.Coding.FirstChange

/-!
# Exponents per unit ramp in the finite digit identity

Pocode 135–188 and Proof-UniversalPrices §3. Keep the algebraic encoding
of OAI's `EncodingParameters` and refine its support bound. A separate
bit length N suffices for the input and every correction. Each compression
uses at most N binary powers, and each correction multiplies the incoming
ramp degree by at least two. The coordinatewise budgets can therefore be
fixed on the original terms before the encoding.

The support induction refines `EncodingParameters.encode_aux` in openai/math,
`lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Encoding/PolynomialEncoding.lean`,
commit 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache 2.0). It tracks
the shorter binary reserve through the same compressions and corrections.
-/

namespace SectionConjecture.LogBound.Coding

noncomputable section

open OAI.Algebra MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {n : ℕ} {g : EncodingParameters} {t : IntegerEncodingPolynomial n}
  {l N : ℕ} {r : ThetaLimit n → ℕ}

/-- Bounds in units of the ramp degree, with s binary powers in reserve.
The exponents in each of the other coordinates have their own bounds. -/
def Rates (r : ThetaLimit n → ℕ) (s : ℕ) (t : IntegerEncodingPolynomial n) : Prop :=
  ∀ m ∈ t.support, ∀ q, m q + (if q = .b then s else 0) ≤ r q * m .u

/-- Compressing an integer of fewer than N bits spends at most N of
the reserved binary powers and leaves every other coordinate unchanged. -/
theorem Rates.squeeze (h : Rates r (2 * N) t) (g : EncodingParameters)
    (ht : ‖t‖ < (2 : ℝ) ^ N) : Rates r N (g.squeeze t) := by
  intro w hw q
  obtain ⟨m, hm, hw⟩ := mem_support_sum hw
  obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := mem_support_mul hw
  obtain ⟨i, hi, -, rfl⟩ := implant_support h₂
  rw [eq_of_mem_support_monomial h₁]
  have hi' := hi.trans
    (representsInteger_integerEncoding _ ((norm_coeff_le m t).trans_lt ht)).degree
  specialize h m hm q
  by_cases hq : q = .b
  · subst q
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, reduceCtorEq,
      Nat.add_zero] at h ⊢
    omega
  · simpa [Finsupp.single_apply, hq, Ne.symm hq] using h

/-- A correction repeats the ramp at least twice. The factorial-coordinate
shaving and reinsertion can only decrease the other exponents. -/
theorem Rates.echoes (h : Rates r N t) (hl : g.Light l t) :
    Rates r (2 * N) (g.echoes t) := by
  intro w hw q
  obtain ⟨m, hm, hw⟩ := mem_support_sum hw
  obtain ⟨d, hd, hw⟩ := mem_support_sum hw
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := mem_support_mul hw
  obtain ⟨i, hi, -, rfl⟩ := implant_support hw₂
  rw [eq_of_mem_support_monomial hw₁]
  have hd' := (Finset.mem_Icc.mp hd).1
  have hle : g.shaved m d + Finsupp.single (ThetaLimit.j (n := n)) i ≤ d • m := by
    rw [← (hl.safe m hm).shaved_add hd']
    exact add_le_add le_rfl (Finsupp.single_le_single.mpr
      (hi.trans totalDegree_integerDivisionPolynomial_le))
  have he : (g.shaved m d + Finsupp.single (ThetaLimit.j (n := n)) i) ThetaLimit.u =
      d * m .u := by
    simp [shaved]
  rw [he, mul_left_comm]
  apply le_trans _ (Nat.mul_le_mul_left d (h m hm q))
  rw [mul_add]
  refine add_le_add (hle q) ?_
  split
  · exact Nat.mul_le_mul_right N hd'
  · simp

/-- The full digit response with bounds sharp enough for a prescribed
ramp price. In addition to the existing hypotheses on the encoder, the
shorter bit length N only has to accommodate the input and one round of
corrections, uniformly in the number of rounds. -/
theorem encode_rates (hg : g.Funded n) (hr : g.Ready 1 t)
    (hN : g.fee n * (g.K * integerDivisionNormBound g.R g.H) < (2 : ℝ) ^ N)
    (ht : ‖t‖ < (2 : ℝ) ^ N) (hs : Rates r (2 * N) t) :
    ∃ u, g.Encodes (g.bill n) t u ∧ Rates r 0 u := by
  suffices ∀ c l : ℕ, g.K < l + c → ∀ t : IntegerEncodingPolynomial n,
      g.Ready l t → ‖t‖ < (2 : ℝ) ^ N → Rates r (2 * N) t →
      ∃ u, g.Encodes (c * g.fee n) t u ∧ Rates r 0 u from
    this g.K 1 (by omega) t hr ht hs
  intro c
  induction c with
  | zero =>
    intro l hl t hr _ _
    have he : t = 0 := by
      by_contra hn
      obtain ⟨m, hm⟩ := support_nonempty.mpr hn
      exact hl.not_ge (by simpa using (hr.safe m hm).lo.trans (hr.safe m hm).hi)
    subst t
    refine ⟨0, ⟨by simp, by simp, ?_⟩, by simp [Rates]⟩
    intro A _ _ x _ _
    simp [response]
  | succ c ih =>
    intro l hl t hr ht hs
    have hlit := hr.squeeze hg.mild
    have hrates := hs.squeeze g ht
    have he : ‖g.echoes (g.squeeze t)‖ < (2 : ℝ) ^ N :=
      (g.echoes_norm _).trans_lt ((mul_le_mul_of_nonneg_right hlit.cost
        (mul_nonneg (Nat.cast_nonneg _) (integerDivisionNormBound_nonneg ..))).trans_lt hN)
    obtain ⟨v, hv, hvr⟩ := ih (l + 1) (by omega) _ (hlit.echoes hg) he (hrates.echoes hlit)
    refine ⟨g.squeeze t - v, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro m hm
      rcases Finset.mem_union.mp (support_sub _ _ _ hm) with h | h
      · exact (hlit.safe m h).pass
      · exact hv.pass m h
    · rw [Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (norm_sub_le ..).trans (add_le_add hlit.cost hv.cost)
    · intro A _ _ x hb hj
      rw [response_sub, hlit.response_eq x hg.r_le hj, hv.pay x hb hj,
        add_sub_cancel_right, hr.eval_squeeze x hb]
    · intro m hm q
      rcases Finset.mem_union.mp (support_sub _ _ _ hm) with h | h
      · refine le_trans ?_ (hrates m h q)
        split <;> omega
      · exact hvr m h q

/-- On inputs with no binary power, start with twice the number of bits as
the cap per unit ramp. The other caps do not change during encoding. -/
theorem encode_binary (hg : g.Funded n) (hr : g.Ready 1 t)
    (hN : g.fee n * (g.K * integerDivisionNormBound g.R g.H) < (2 : ℝ) ^ N)
    (ht : ‖t‖ < (2 : ℝ) ^ N) (hb : ∀ m ∈ t.support, m .b = 0)
    (hx : ∀ m ∈ t.support, ∀ q, q ≠ .b → m q ≤ r q * m .u) :
    ∃ u, g.Encodes (g.bill n) t u ∧
      ∀ m ∈ u.support, m .b ≤ 2 * N * m .u ∧ ∀ q, q ≠ .b → m q ≤ r q * m .u := by
  let w := fun q => if q = ThetaLimit.b then 2 * N else r q
  have h : Rates w (2 * N) t := by
    intro m hm q
    by_cases hq : q = .b
    · subst q
      simpa [w, hb m hm] using Nat.le_mul_of_pos_right (2 * N) (hr.safe m hm).pos
    · simpa [w, hq] using hx m hm q hq
  obtain ⟨u, hu, hrates⟩ := encode_rates hg hr hN ht h
  refine ⟨u, hu, fun m hm => ⟨?_, fun q hq => ?_⟩⟩
  · simpa [w] using hrates m hm .b
  · simpa [w, hq] using hrates m hm q

end
end SectionConjecture.LogBound.Coding
