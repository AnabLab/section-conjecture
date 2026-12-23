import SectionConjecture.LogBound.LocalFourier.Spectral

/-!
# The two directions of a Fourier factor

Each factor of the finite frame in [S], lines 9552–9590, has one
parameter per simultaneous operation and one unit per parameter. It is
sufficient to check scalar monomials of these units for signed exponents.
-/

namespace SectionConjecture.LogBound.LocalFourier

noncomputable section

open OAI.NumberTheory.Transcendence
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis OAI.Analysis.Fourier
open LocalTaylor PowerSeries

variable [UltrametricAbsoluteValue ℂ]

/-- The parameters act additively through a single group. Distinct
factors can have different sets of parameters. -/
structure Factor (Γ J : Type) [Group Γ] [Fintype J] (N : ℕ) where
  move : (J → ZMod N) → Γ
  add : ∀ d e, move (d + e) = move d * move e
  w : J → ℂ⟦X⟧ˣ
  weight : ∀ (j : J → ℤ) (i : ℕ), ν (coeff i (∏ k, (w k ^ j k).val)) ≤ 1

namespace Factor

variable {L Γ J : Type} [DecidableEq L] [Group Γ] [Fintype J] [DecidableEq J]
  {N : ℕ} [NeZero N] {ζ : ℂ} (p : Factor Γ J N) (ρ : Γ →* Equiv.Perm L)

/-- The Fourier generating matrix in the forward direction. -/
def matrix (ζ : ℂ) : Matrix L L ℂ⟦X⟧ :=
  characterMatrix ζ (ρ ∘ p.move) fun k => (p.w k).val

/-- The same projectors with inverse scalar units. -/
def undo (ζ : ℂ) : Matrix L L ℂ⟦X⟧ :=
  characterMatrix ζ (ρ ∘ p.move) fun k => ((p.w k)⁻¹).val

variable (hζ : IsPrimitiveRoot ζ N)
include hζ

/-- The two factors cancel in the series ring. -/
theorem cancel [Fintype L] : p.matrix ρ ζ * p.undo ρ ζ = 1 :=
  character_inverse hζ ρ p.move p.add p.w

variable [Fintype Γ] (hN : ν (N : ℂ) = 1)
include hN

/-- The forward matrix has a presentation with integral permutation weights. -/
theorem direct (i : ℕ) : Coefficient ρ (atDegree i (p.matrix ρ ζ)) := by
  apply character hN hζ
  intro j
  simpa only [zpow_natCast, Units.val_pow_eq_pow_val] using
    p.weight (fun k => ((j k).val : ℤ)) i

/-- The matrix for inverse transport has the same coefficient bound. -/
theorem reverse (i : ℕ) : Coefficient ρ (atDegree i (p.undo ρ ζ)) := by
  apply character hN hζ
  intro j
  simpa only [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val] using
    p.weight (fun k => -((j k).val : ℤ)) i

end Factor

end
end SectionConjecture.LogBound.LocalFourier
