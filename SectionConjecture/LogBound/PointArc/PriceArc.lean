import SectionConjecture.LogBound.MovingGates.ChartArc
import SectionConjecture.LogBound.PointArc.Endpoint

/-!
# Prices of the chart arc on the ordinary coordinates

Trperiod 779–848 and 981–1009, trchoice 42–60. The coordinates of the fixed chart after
the digit substitution satisfy the price hypothesis of `match_iff_endpoint`. Over the
chosen prime the initial scaling keeps the time slope zero. At every other embedding the
common slope of the radial integration bounds all nonconstant coefficients.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointArc

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith PeriodBounds Real
open MovingGates.Radial Ground

variable {S J F K I M : Type} [Field F] [Field K] [Fintype J]
    {φ : F →+* qbar} {v : Emb qbar} {p : Nat.Primes} {a d : ℕ} {A L : ℝ}
    (U : Ground.Rule φ v p d) (w : S → ℕ) (c : ℕ) (P : Ground.Chart φ S J a A L)
    (y : J → Ground.Small φ v U.t d) (ψ : F →+* K) (i : S)
    (ι : I ↪ M) (t b : I) (n N : ℕ) (o : Emb qbar)
    (σ : K →+* completedAt o.base) (h : M → ℝ)

def priceArcGoal : Prop :=
  let x := coefficients ψ (U.arc w c P y) i
  let H := log (Fintype.card J) + (L + 1) + U.D + 1
  0 ≤ L → (∀ z, ‖σ (ψ z)‖ = o.abv (φ z)) →
  x 0 ≠ 0 → ¬ p.val ∣ N →
  charge x n o.base σ N ≤ h (ι b) →
  (o.base = some p → 0 ≤ h (ι t) ∧ loss x o.base σ N ≤ c * log p.val) →
  (o.base ≠ some p →
    (o.arch (archRate p c H) + MovingGates.Radial.loss n o) +
      charge x n o.base σ N ≤ h (ι t)) →
  Priced x ι t b n o.base σ N h

/-- In positive degree the centre drops out and only the integrated digit terms remain. -/
theorem norm_coefficients_arc (hσ : ∀ z, ‖σ (ψ z)‖ = o.abv (φ z)) {m : ℕ} (hm : 0 < m) :
    ‖σ (coefficients ψ (U.arc w c P y) i m)‖ = o.abv (MovingGates.Radial.coeff p c
      (grouped (lifted φ (w i) (P.coeff i)) (φ ∘ U.d) (U.digits ∘ y)) m) := by
  rw [coefficients, hσ, ← PowerSeries.coeff_map, Rule.arc, coordinate_map, map_add,
    PowerSeries.coeff_C, ite_eq_right hm.ne', zero_add, MovingGates.Radial.series,
    PowerSeries.coeff_mk]

/-- The chart growth and the alphabet bound the numerators of each arc coordinate. -/
theorem numerators_arc (hL : 0 ≤ L) :
    Numerators (log (Fintype.card J) + (L + 1) + U.D + 1) n
      (grouped (lifted φ (w i) (P.coeff i)) (φ ∘ U.d) (U.digits ∘ y)) :=
  grouped_bound _ _ _ (by linarith) U.nonneg (lifted_bound φ (w i) (P.growth i)) U.bound n

/-- The arc of the fixed rule and chart is priced on each ordinary coordinate. Over the
chosen prime its time slope is zero, and elsewhere it uses the stated common slope. -/
theorem price_arc : priceArcGoal U w c P y ψ i ι t b n N o σ h := by
  intro hL hσ _ _ hb hp ho
  have ha := numerators_arc U w P y i n hL
  by_cases hop : o.base = some p
  · obtain ⟨ht, hl⟩ := hp hop
    refine ⟨hb, Or.inl ⟨by simp [hop], ht, fun m hm hmn => ?_⟩⟩
    rw [norm_coefficients_arc U w c P y ψ i o σ hσ hm]
    refine (coeff_selected p c _ hop fun j hj => ?_).trans (exp_le_exp.mpr (neg_le_neg hl))
    simpa [Emb.arch, hop] using ha o m hm hmn j hj
  · have hH : 0 ≤ log (Fintype.card J) + (L + 1) + U.D + 1 := by
      linarith [log_natCast_nonneg (Fintype.card J), U.nonneg]
    refine priced_of_geometric _ ι t b n hb (ho hop) fun m hm hmn => ?_
    rw [norm_coefficients_arc U w c P y ψ i o σ hσ hm]
    exact coeff_le p c hH n ha o hm hmn

end SectionConjecture.LogBound.PointArc
