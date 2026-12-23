import SectionConjecture.LogBound.MixedCoefficients.Data
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ThetaBasic

/-!
# Normal convergence inside the weighted polydisk

Theorem C.2 (`thm:many`). Clear the prescribed poles before
bounding the terms on a smaller closed polydisk.
-/

namespace SectionConjecture.LogBound.MixedCoefficients

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Places PadicSchanuel
open scoped Classical

variable {m : ℕ}

/-- Theorem C.2 (`thm:many`), geometric decay after multiplication
by the monomial that clears the poles. For s < r the summands are
bounded by B times the product of (s/r)^(a i), since each weight
is at least one. Use `Exponential.Siegel.summable_fin_prod` and
the summability of the geometric series. -/
theorem normal {w : Fin m → ℕ} (hw : ∀ i, 0 < w i)
    {u : (Fin m → ℕ) → ℝ} (hu : ∀ a, 0 ≤ u a) {B s r : ℝ}
    (hs : 0 ≤ s) (hr : s < r) (hB : 0 ≤ B)
    (h : ∀ a, u a * r ^ degree w a ≤ B) :
    Summable (fun a => u a * s ^ degree w a) := by
  sorry

end
end SectionConjecture.LogBound.MixedCoefficients
