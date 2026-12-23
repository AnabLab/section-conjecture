import SectionConjecture.LogBound.Branches.Polynomial
import Mathlib.Analysis.Normed.Algebra.Basic

/-!
# A first order estimate in the moving last variable

In Proposition 12.1 parameters can move as well as roots. We compare
two values over the same new parameters using the derivative at the
old parameters. The error involves the distance to the centre only once.
-/

open OAI.NumberTheory.Transcendence.Arith.Elim
open MvPolynomial

namespace SectionConjecture.LogBound.Branches

noncomputable section

variable {ι K B : Type} [NormedField K] [NormedCommRing B]
  [NormedAlgebra K B] {a : ι → K} {w : K}

/-- Base value of the vertical derivative, viewed in the receiving algebra. -/
def slope (B : Type) [NormedCommRing B] [NormedAlgebra K B]
    (a : ι → K) (w : K) (P : MvPolynomial (Option ι) ℤ) : B :=
  algebraMap K B ((atTuple a P).derivative.eval w)

private theorem transfer (x : ι → K) (P : MvPolynomial ι ℤ) :
    algebraMap K B (aeval x P) = aeval (algebraMap K B ∘ x) P := by
  let f := (Algebra.ofId K B).restrictScalars ℤ
  change f (aeval x P) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl

private theorem slope_mul (a : ι → K) (w : K) (P Q : MvPolynomial (Option ι) ℤ) :
    slope B a w (P * Q) =
      slope B a w P * aeval (algebraMap K B ∘ snoc a w) Q +
      aeval (algebraMap K B ∘ snoc a w) P * slope B a w Q := by
  simp only [slope, map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
    Polynomial.eval_mul, eval_atTuple, map_add, transfer]

variable [NormOneClass B] [IsUltrametricDist B] {r : ℝ}

omit [NormOneClass B] in
/-- Product rule for a difference taken away from the centre. -/
private theorem product {p q p' q' p₀ q₀ d e h : B}
    (hp : ‖p₀‖ ≤ 1) (hq : ‖q₀‖ ≤ 1) (hp' : ‖p' - p₀‖ ≤ r) (hq' : ‖q - q₀‖ ≤ r)
    (hv : ‖p - p'‖ ≤ ‖h‖) (hu : ‖q - q'‖ ≤ ‖h‖)
    (hd : ‖p - p' - d * h‖ ≤ r * ‖h‖) (he : ‖q - q' - e * h‖ ≤ r * ‖h‖) :
    ‖p * q - p' * q' - (d * q₀ + p₀ * e) * h‖ ≤ r * ‖h‖ := by
  rw [show p * q - p' * q' - (d * q₀ + p₀ * e) * h =
    ((p - p' - d * h) * q₀ + p₀ * (q - q' - e * h)) +
      ((q - q₀) * (p - p') + (p' - p₀) * (q - q')) by ring]
  refine sum_le (sum_le ?_ ?_) (sum_le (prod_le hq' hv) (prod_le hp' hu))
  · simpa only [mul_one] using prod_le hd hq
  · simpa only [one_mul] using prod_le hp he

theorem taylor {x : ι → B} {y z : B} (ha : ∀ i, ‖a i‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hr : 0 ≤ r) (hxa : ∀ i, ‖x i - algebraMap K B (a i)‖ ≤ r)
    (hy' : ‖y - algebraMap K B w‖ ≤ r) (hz' : ‖z - algebraMap K B w‖ ≤ r)
    (P : MvPolynomial (Option ι) ℤ) :
    ‖aeval (snoc x y) P - aeval (snoc x z) P - slope B a w P * (y - z)‖ ≤ r * ‖y - z‖ := by
  have h₀ (i) : ‖(algebraMap K B ∘ snoc a w) i‖ ≤ 1 := by
    rw [Function.comp_apply, norm_algebraMap']
    exact snoc_bound ha hw i
  have line (Q : MvPolynomial (Option ι) ℤ) :
      ‖aeval (snoc x y) Q - aeval (snoc x z) Q‖ ≤ ‖y - z‖ :=
    nonexpanding (snoc_bound hx hy) (snoc_bound hx hz) (norm_nonneg _)
      (snoc_sub (fun i => by simp) le_rfl) Q
  have near {v : B} (hv : ‖v‖ ≤ 1) (h : ‖v - algebraMap K B w‖ ≤ r)
      (Q : MvPolynomial (Option ι) ℤ) :
      ‖aeval (snoc x v) Q - aeval (algebraMap K B ∘ snoc a w) Q‖ ≤ r :=
    nonexpanding (snoc_bound hx hv) h₀ hr (by rintro (_|i); exact h; exact hxa i) Q
  have hn : 0 ≤ r * ‖y - z‖ := mul_nonneg hr (norm_nonneg _)
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : atTuple a (C c) = Polynomial.C (c : K) := by simp [atTuple]
    simpa [slope, hc] using hn
  | add P Q hp hq =>
    have h : slope B a w (P + Q) = slope B a w P + slope B a w Q := by
      simp [slope]
    rw [map_add, map_add, h, add_mul, add_sub_add_comm, add_sub_add_comm]
    exact sum_le hp hq
  | mul_X P i hp =>
    rw [map_mul, map_mul, slope_mul]
    apply product (bounded h₀ P) (bounded h₀ (X i)) (near hz hz' P)
      (near hy hy' (X i)) (line P) (line (X i)) hp
    cases i <;> simpa [slope, atTuple, snoc] using hn

end
end SectionConjecture.LogBound.Branches
