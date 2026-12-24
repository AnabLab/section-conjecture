import SectionConjecture.LogBound.ShortTranslations.Span
import SectionConjecture.LogBound.DigitBlocks.Coefficients

/-!
# Falling factorial coordinates on a finite coefficient ring

Lemma 20.2 (`lem:nominated`) and Theorem 17.4 (`thm:short`). Use polynomials, including over rings with zero divisors.
-/

namespace SectionConjecture.LogBound.ShortTranslations

noncomputable section

open Ranks DigitBlocks
variable {h d b l w : ℕ}
open MvPolynomial

variable {R : Type} [CommRing R]

/-- Synthesize an actual polynomial from the coefficient vector. -/
def write (R : Type) [CommRing R] (h d : ℕ) :
    (Request h d → R) →ₗ[R] MvPolynomial (Fin h) R :=
  Fintype.linearCombination R (fun μ : Request h d => term X μ.exp)

/-- Exact image of the integral coefficient map. -/
theorem range_write (R : Type) [CommRing R] (h d : ℕ) :
    (write R h d).range = restrictTotalDegree (Fin h) R d := by
  rw [write, Fintype.range_linearCombination]
  exact span_eq _ _ _

/-- The map with its polynomial degree cutoff. -/
def bounded (R : Type) [CommRing R] (h d : ℕ) :
    (Request h d → R) →ₗ[R] restrictTotalDegree (Fin h) R d :=
  (write R h d).codRestrict _ fun x =>
    (range_write R h d) ▸ (LinearMap.mem_range_self (write R h d) x)

/-- Every polynomial of the given degree has integral
coefficients in the falling factorial basis. -/
theorem onto (R : Type) [CommRing R] (h d : ℕ) :
    Function.Surjective (bounded R h d) := by
  intro P
  obtain ⟨x, hx⟩ := (show P.val ∈ (write R h d).range by rw [range_write]; exact P.property)
  exact ⟨x, Subtype.ext hx⟩

/-- The coordinate isomorphism. Surjectivity and the ordinary
monomial count suffice over a finite ring. In particular there
is no assumption on the number of distinct polynomial functions. -/
def basis (R : Type) [CommRing R] [Finite R] (h d : ℕ) :
    (Request h d → R) ≃ₗ[R] restrictTotalDegree (Fin h) R d :=
  LinearEquiv.ofBijective (bounded R h d)
    ⟨(Finite.injective_iff_surjective_of_equiv (cardinality R h d)).mpr (onto R h d), onto R h d⟩

/-- Evaluation recovers the original linear functional. -/
theorem eval_write (x : Request h d → R) (z : Fin h → R) :
    eval z (write R h d x) = value z x := by
  rw [write, Fintype.linearCombination_apply, map_sum]
  change _ = ∑ μ, term z μ.exp * x μ
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [smul_eq_C_mul, map_mul, eval_C, mul_comm]
  simp only [term, map_prod, map_sub, map_natCast, eval_X]

/-- Evaluation works in particular at the origin, with no
factor depending on d. -/
theorem constant (x : Block h d b) :
    eval 0 (write (ZMod (2 ^ b)) h d x) = x (origin h d) := by
  rw [eval_write, ← Coefficients.row_origin x, ← request]
  simp [origin]
  rfl

end
end SectionConjecture.LogBound.ShortTranslations
