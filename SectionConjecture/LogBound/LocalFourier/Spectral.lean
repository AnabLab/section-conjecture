import SectionConjecture.LogBound.LocalFourier.Series
import OAI.Analysis.Fourier.SpectralProjectors
import OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.SmallDivisors

/-!
# Group coefficients of the spectral projectors

[S], lines 9552–9590, and Lemma 21.5 (`lem:fixD`). Use the simultaneous
additive action on the registers. Each frequency indexes a joint
projector, with denominator the order of the full group of parameters.
-/

namespace SectionConjecture.LogBound.LocalFourier

noncomputable section

open OAI.NumberTheory.Transcendence
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis OAI.Analysis.Fourier
open LocalTaylor PowerSeries

variable {L Γ J : Type} [DecidableEq L] [Group Γ] [Fintype Γ] [Fintype J]
  [DecidableEq J] {N : ℕ} [NeZero N] {ζ : ℂ} [UltrametricAbsoluteValue ℂ]
  (hN : ν (N : ℂ) = 1) (hζ : IsPrimitiveRoot ζ N) (ρ : Γ →* Equiv.Perm L)

include hN hζ

/-- The denominator and root of unity both have value one. The
parameter group may act through a proper quotient. -/
theorem projector (p : (J → ZMod N) → Γ) (j : J → ZMod N) :
    Coefficient ρ (spectralProjector ζ (ρ ∘ p) j) := by
  unfold spectralProjector
  apply smul
  · rw [map_inv₀, Fintype.card_fun, ZMod.card, Nat.cast_pow, map_pow, hN, one_pow, inv_one]
  · apply sum
    intro d _
    apply single
    rw [map_pow, PadicSchanuel.Radicals.abs_primitive hζ ν, one_pow]

/-- Extracting a Taylor coefficient of the Fourier generating matrix.
The scalar condition is tested only on the frequency monomials. -/
theorem character (p : (J → ZMod N) → Γ) (w : J → ℂ⟦X⟧)
    (i : ℕ) (hw : ∀ j : J → ZMod N, ν (coeff i (∏ k, w k ^ (j k).val)) ≤ 1) :
    Coefficient ρ (atDegree i (characterMatrix ζ (ρ ∘ p) w)) := by
  rw [characterMatrix, map_sum]
  apply sum
  intro j _
  rw [atDegree_smul]
  exact smul (hw j) (projector hN hζ ρ p j)

omit hN [Fintype Γ] [UltrametricAbsoluteValue ℂ] in
/-- Inverting the units inverts the generating matrix. The action must
respect addition of the full vector of sheet parameters. -/
theorem character_inverse [Fintype L] (p : (J → ZMod N) → Γ)
    (hp : ∀ d e, p (d + e) = p d * p e) (w : J → ℂ⟦X⟧ˣ) :
    characterMatrix ζ (ρ ∘ p) (fun k => (w k).val) *
      characterMatrix ζ (ρ ∘ p) (fun k => ((w k)⁻¹).val) = 1 := by
  have hm : ∀ d e, (ρ ∘ p) (d + e) = (ρ ∘ p) d * (ρ ∘ p) e :=
    fun d e => by simp only [Function.comp_apply, hp, map_mul]
  rw [← characterMatrix_mul hζ hm]
  have hw : (fun k => (w k).val) * (fun k => ((w k)⁻¹).val) = (1 : J → ℂ⟦X⟧) :=
    funext fun k => (w k).val_inv
  rw [hw, characterMatrix_one hζ hm]

end
end SectionConjecture.LogBound.LocalFourier
