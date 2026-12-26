import SectionConjecture.LogBound.Coding.SharedSeed

/-!
# Common normalization and independence of the shared response

Pocode 148–188 and 229–265. The auxiliary selector of the shared
encoder can stay at one. Neither moving coordinate is used, so the
pure response has the same value along both final transports.
-/

namespace SectionConjecture.LogBound.Coding

noncomputable section

open OAI.Algebra MvPolynomial
open OAI.NumberTheory.Transcendence PadicSchanuel Encoding EncodingParameters PolyAction

variable {n : ℕ} {g : EncodingParameters} {p : MvPolynomial (Key n) ℤ}
  {f : MvPolynomial (Key n) ℚ} {u : IntegerEncodingPolynomial n}
  {A : Type} [CommRing A] [Algebra ℚ A] {x y : ThetaLimit n → A}

/-- Two arbitrary values for the unused coordinates, even away from
their designated jets, have identical truncated responses. -/
theorem shared_response_congr (r K : ℕ)
    (h : ∀ m ∈ u.support, m .c = 0 ∧ m .w = 0)
    (hxy : ∀ i, i ≠ .c → i ≠ .w → x i = y i) :
    response x r K u = response y r K u := by
  refine Finset.sum_congr rfl fun m hm => ?_
  have he : monoEval m x = monoEval m y := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finsupp.mem_support_iff] at hi
    exact congrArg (· ^ m i) (hxy i (by rintro rfl; exact hi (h m hm).1)
      (by rintro rfl; exact hi (h m hm).2))
  simp only [pulses, bounce, he]

/-- The same full germ R! · u · j^R as for the switched response.
Only the binary and factorial jets are constrained. The dummy selector
v may be specialized to one with no independent jet variable. -/
theorem shared_response (h : g.AdmissibleJetPolynomial 1 f) (he : g.e = false)
    (hp : map (algebraMap ℤ ℚ) p = C (g.divisor 1 : ℚ) * f)
    (hu : g.Encodes (g.bill n) (g.seed 1 p) u)
    (hz : ∀ m ∈ u.support, m .c = 0 ∧ m .w = 0)
    (hb : (2 - x .b) ^ g.R = 0) (hj : (x .j - g.H) ^ g.R = 0) (hv : x .v = 1) :
    (g.r - 1).factorial * response x g.r g.K u =
      g.R.factorial * x .u * x .j ^ g.R * aeval (x ∘ port) f := by
  let z := Function.update x .c 1
  have hz' : ∀ i, i ≠ .c → i ≠ .w → x i = z i :=
    fun i hi _ => (Function.update_of_ne hi _ _).symm
  have hR := (h.r_pos.trans_le h.r_le).ne'
  have flat : g.NilpotentCoordinateConditions 1 true z := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [z] using hb
    · simpa [z] using hj
    · simp [z, zero_pow hR]
    · simp [z, seat, he, hv, zero_pow hR]
  have hport : z ∘ port = x ∘ port := by
    funext i
    cases i <;> simp [z, port]
  rw [shared_response_congr _ _ hz hz', hu.pay z flat.binary flat.crown,
    seed_eval hp h.r_le flat, hport]
  simp [z]

end
end SectionConjecture.LogBound.Coding
