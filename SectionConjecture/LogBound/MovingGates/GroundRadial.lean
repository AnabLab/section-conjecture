import SectionConjecture.LogBound.MovingGates.HomogeneousJet
import SectionConjecture.LogBound.MovingGates.ArcSubstitution

/-!
# Substituting digits in a series over the chosen field

Trperiod 779–848. A group coordinate has weight zero and a
logarithmic coordinate has weight one. In the same expansion,
multiply a homogeneous group term by its degree to cancel the
radial integration denominator. The constant stays separate.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Ground

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds Finset Real

variable {F ι κ : Type} [Field F] [Fintype ι] (φ : F →+* qbar)
  (w : ℕ) (u : (j : ℕ) → (Fin j → ι) → F) (d : κ → F) (r : ι → ℕ → κ)
  (p : Nat.Primes) (c : ℕ)

/-- The numerators of the two kinds of coordinate in the common formula. -/
def numerator (j : ℕ) (s : Fin j → ι) :=
  if w = 0 then (j : F) * u j s else u j s

/-- Homogeneous substitution over F, before integration. -/
def term (j : ℕ) : PowerSeries F :=
  ∑ s : Fin j → ι, PowerSeries.C (numerator w u j s) *
    ∏ i, PowerSeries.mk (fun l => d (r (s i) l))

/-- The expansion including the constant, still over the fixed number field. -/
def coordinate (a : F) : PowerSeries F :=
  PowerSeries.C a + PowerSeries.mk fun m => ∑ j ∈ Icc 1 m,
    PowerSeries.coeff (m - j) (term w u d r j) * (p.val : F) ^ ((c + 1) * j) / j

/-- The homogeneous terms as seen by the coefficient estimates. -/
def lifted (j : ℕ) (s : Fin j → ι) := φ (numerator w u j s)

private theorem term_map (j : ℕ) :
    PowerSeries.map φ (term w u d r j) = component (lifted φ w u) (φ ∘ d) r j := by
  have hm (i) : PowerSeries.map φ (PowerSeries.mk fun l => d (r i l)) =
      PowerSeries.mk fun l => φ (d (r i l)) := by
    apply PowerSeries.ext
    intro m
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  simp only [term, map_sum, map_mul, PowerSeries.map_C, map_prod, hm, component, lifted,
    Function.comp_def]

/-- Extend the coefficients to the closure without altering the digit sequence. -/
theorem coordinate_map (a : F) :
    PowerSeries.map φ (coordinate w u d r p c a) =
      PowerSeries.C (φ a) + series p c (grouped (lifted φ w u) (φ ∘ d) r) := by
  rw [coordinate, map_add, PowerSeries.map_C]
  refine congrArg (PowerSeries.C (φ a) + ·) ?_
  apply PowerSeries.ext
  intro m
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, series, coeff, grouped,
    map_sum, map_div₀, map_mul, map_pow, map_natCast]
  simp only [← PowerSeries.coeff_map, term_map]

variable {u d}

omit [Fintype ι] in
theorem lifted_integral (hu : ∀ j s, IsIntegral ℤ (φ (u j s))) (j s) :
    IsIntegral ℤ (lifted φ w u j s) := by
  unfold lifted numerator
  split
  · rw [map_mul, map_natCast]
    exact (isIntegral_natCast j).mul (hu _ _)
  · exact hu _ _

omit [Fintype ι] in
theorem lifted_bound {L : ℝ}
    (hu : ∀ (v : Emb qbar) (j : ℕ), 0 < j → ∀ s, v.abv (φ (u j s)) ≤ exp (v.arch (L * j))) :
    ∀ (v : Emb qbar) (j : ℕ), 0 < j → ∀ s,
      v.abv (lifted φ w u j s) ≤ exp (v.arch ((L + 1) * j)) := by
  intro v j hj s
  unfold lifted numerator
  split
  · rw [map_mul, map_natCast]
    exact group_bound (fun j s => φ (u j s)) hu v j hj s
  · refine (hu v j hj s).trans (exp_le_exp.mpr ?_)
    unfold Emb.arch
    split
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    · exact le_rfl

end

end SectionConjecture.LogBound.MovingGates.Radial.Ground
