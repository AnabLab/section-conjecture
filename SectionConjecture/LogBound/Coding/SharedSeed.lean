import SectionConjecture.LogBound.Coding.BandTransmission

/-!
# Shared monomials at the two changes

Pocode 148–188 and 229–265. The shared terms use neither the
denominator shaper nor the moving shutter. The auxiliary selector
of the polynomial identity is evaluated at 1. Keep separate prices
for the input degrees, the binary digits and the factorial powers.
-/

namespace SectionConjecture.LogBound.Coding

noncomputable section

open Real MvPolynomial OAI.Algebra
open OAI.NumberTheory.Transcendence.PadicSchanuel Encoding EncodingParameters
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {n : ℕ} {g : EncodingParameters} {p : MvPolynomial (Key n) ℤ}
  {f : MvPolynomial (Key n) ℚ}

/-- The quotient and the shutter variables have zero budget. -/
def sharedRates (R : ℕ) (f : MvPolynomial (Key n) ℚ) : ThetaLimit n → ℕ
  | .u => 1
  | .j => R
  | .v => (selectorPolynomial R).totalDegree
  | .t | .x _ => f.totalDegree
  | .w | .c | .b => 0

theorem shared_shape (he : g.e = false)
    (hp : map (algebraMap ℤ ℚ) p = C (g.divisor 1 : ℚ) * f)
    {m : Exponent n} (hm : m ∈ (g.seed 1 p).support) :
    m .u = 1 ∧ m .b = 0 ∧ ∀ q, m q ≤ sharedRates g.R f q := by
  obtain ⟨_, hl, _, hr, rfl⟩ := mem_support_mul hm
  obtain ⟨_, hcore, _, hsel, rfl⟩ := mem_support_mul hl
  obtain ⟨_, hsol, w, hw, rfl⟩ := mem_support_mul hr
  obtain ⟨i, hi, _, rfl⟩ := implant_support hsel
  obtain ⟨b, hb, _, rfl⟩ := implant_support hsol
  rw [eq_of_mem_support_monomial hcore]
  have h0 : b = 0 := Nat.eq_zero_of_le_zero (hb.trans (by simpa [he] using solvent_degree g 1))
  have hquiet : ∀ q : ThetaLimit n, q = .u ∨ q = .j ∨ q = .b ∨ q = .v ∨ q = .w ∨ q = .c →
      w q = 0 := by
    intro q hq
    apply payload_zero hw
    rintro ⟨(_|_), rfl⟩ <;> simp [port] at hq
  have hu := hquiet .u (by simp)
  have hj := hquiet .j (by simp)
  have hbin := hquiet .b (by simp)
  have hv := hquiet .v (by simp)
  have hw' := hquiet .w (by simp)
  have hc := hquiet .c (by simp)
  simp only [core, Finsupp.add_apply, seat, he, Bool.false_eq_true, ↓reduceIte, h0,
    Finsupp.single_zero, zero_add]
  refine ⟨by simp [hu], by simp [hbin], fun q => ?_⟩
  have h := payload_bound hp hw q
  cases q <;> simp_all only [sharedRates, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
    Nat.add_zero, Nat.zero_add, le_refl]

/-- Compressing and repeating the integer code still uses neither
of the final two coordinates. -/
theorem shared_encode (h : g.AdmissibleJetPolynomial 1 f) (he : g.e = false)
    (hp : map (algebraMap ℤ ℚ) p = C (g.divisor 1 : ℚ) * f)
    {L : ℝ} (hb : g.price 1 f ≤ exp L) :
    ∃ u, g.Encodes (g.bill n) (g.seed 1 p) u ∧ ∀ m ∈ u.support,
      (m .b : ℝ) ≤ 2 * (max L (correction g n) / log 2 + 1) * m .u ∧
      ∀ q, q ≠ .b → m q ≤ sharedRates g.R f q * m .u := by
  have ready : g.Ready 1 (g.seed 1 p) :=
    ⟨fun _ => h.safe hp, (seed_cost hp).trans_lt h.affordable⟩
  refine encode_price h.toFunded ready ((seed_cost hp).trans hb)
    (fun m hm => (shared_shape he hp hm).2.1) ?_
  intro m hm q _
  obtain ⟨hu, _, hq⟩ := shared_shape he hp hm
  simpa only [hu, mul_one] using hq q

end
end SectionConjecture.LogBound.Coding
