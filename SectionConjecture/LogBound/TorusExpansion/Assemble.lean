import SectionConjecture.LogBound.RegularForms.Bounded
import SectionConjecture.LogBound.RationalRows.Bound
import SectionConjecture.LogBound.MovingGates.SeriesValue

/-!
# One list of power series in the order of the tuple

Trperiod 779–855. The group entries have weight zero. All logarithms
and torus entries have weight one. Translation by one on the
logarithmic slots preserves the bound on their derivatives.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open Division OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates.Radial

variable {σ τ ρ J F : Type} [Field F] {n : ℕ} {φ : F →+* qbar} {B L : ℝ}

/-- Insert the translated logarithms between the two lists of regular functions. -/
def assemble (g : σ ⊕ τ → MvPowerSeries J F) (h : ρ ⊕ Fin n → MvPowerSeries J F) :
    Slots σ ρ n ⊕ τ → MvPowerSeries J F :=
  Sum.elim (Sum.elim (g ∘ Sum.inl) (fun i => 1 + h i)) (g ∘ Sum.inr)

theorem enlarge {w : ℕ} {g : MvPowerSeries J F} (h : Ground.Bounded φ w g B)
    (hL : B ≤ L) : Ground.Bounded φ w g L := by
  unfold Ground.Bounded at h ⊢
  split <;> rename_i hw
  · rw [ite_eq_left hw] at h
    exact fun v d hd => (h v d hd).trans (Real.exp_le_exp.mpr
      (v.arch_mono (mul_le_mul_of_nonneg_right hL (by positivity))))
  · rw [ite_eq_right hw] at h
    exact fun v i d => (h v i d).trans (Real.exp_le_exp.mpr
      (v.arch_mono (mul_le_mul_of_nonneg_right hL (by positivity))))

theorem translate {g : MvPowerSeries J F} (h : Ground.Bounded φ 1 g B) :
    Ground.Bounded φ 1 (1 + g) B := by
  simp only [Ground.Bounded, one_ne_zero, ite_false, map_add, Derivation.map_one_eq_zero,
    zero_add] at h ⊢
  exact h

theorem assembled_bounds {g : σ ⊕ τ → MvPowerSeries J F} {h : ρ ⊕ Fin n → MvPowerSeries J F}
    (hg : ∀ i w, Ground.Bounded φ w (g i) L) (hh : ∀ i, Ground.Bounded φ 1 (h i) B)
    (i : Slots σ ρ n ⊕ τ) :
    Ground.Bounded φ (RationalRows.weight Complexity.lie i) (assemble g h i) (max L B) := by
  rcases i with (j | j) | j
  · exact enlarge (hg (.inl j) 0) (le_max_left ..)
  · exact enlarge (translate (hh j)) (le_max_right ..)
  · exact enlarge (hg (.inr j) 1) (le_max_left ..)

end
end SectionConjecture.LogBound.TorusExpansion
