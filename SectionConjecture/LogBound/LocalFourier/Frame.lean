import SectionConjecture.LogBound.LocalFourier.Factor
import SectionConjecture.LogBound.LocalTaylor.Transport

/-!
# The ordered Fourier frame gives the normalized jet data

The extension in §18 (`sec:code4`) has all the sheet shears on the
left and the moving logarithm translation on the right. Assemble both
directions of Lemma 21.5 (`lem:fixD`) from factors through a common
permutation group at a single marked endpoint.
-/

namespace SectionConjecture.LogBound.LocalFourier

noncomputable section

open OAI.NumberTheory.Transcendence
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis OAI.Analysis.Fourier
open LocalTaylor PowerSeries

variable {L Γ J : Type} [Fintype L] [DecidableEq L] [Group Γ]
  [Fintype J] [DecidableEq J] {N : ℕ} [NeZero N] {ζ : ℂ}
  [UltrametricAbsoluteValue ℂ] (ρ : Γ →* Equiv.Perm L)
  (s : Factor Γ J N) (t : Factor Γ Unit N)

/-- Inverting the series uses the opposite order of the two factors. -/
theorem cancel (hζ : IsPrimitiveRoot ζ N) :
    s.matrix ρ ζ * t.matrix ρ ζ * (t.undo ρ ζ * s.undo ρ ζ) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (t.matrix ρ ζ), t.cancel ρ hζ, Matrix.one_mul,
    s.cancel ρ hζ]

variable [Fintype Γ]

/-- The Taylor frame for any cutoff at this endpoint. Its forward and
backward matrices are coefficients of the actual Fourier products. -/
def frame (hζ : IsPrimitiveRoot ζ N) (hN : ν (N : ℂ) = 1)
    {a : ℂ} (ha : ν a = 1) (n : ℕ) : LocalTaylor.Frame ρ n where
  endpoint := a
  unit := ha
  forward i := atDegree i (s.matrix ρ ζ * t.matrix ρ ζ)
  backward i := atDegree i (t.undo ρ ζ * s.undo ρ ζ)
  product := inverse (cancel ρ s t hζ) n
  direct i _ := product (s.direct ρ hζ hN) (t.direct ρ hζ hN) i
  reverse i _ := product (t.reverse ρ hζ hN) (s.reverse ρ hζ hN) i

end
end SectionConjecture.LogBound.LocalFourier
