import SectionConjecture.LogBound.Coding.GroundRows
import SectionConjecture.LogBound.MovingGates.ArcSubstitution

/-!
# Evaluating the actual equations over a common number field

Trperiod 886–935. The point denominators may enlarge the single
clearing integer of the entire list. The evaluations and their
estimates use this same list at every embedding.
-/

namespace SectionConjecture.LogBound.Coding.GroundRows

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds
open MvPolynomial Real Finset Complexity MovingGates.Radial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {k S : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  {F : Type} [Field F] [NumberField F] (ι : F →+* k) (τ : F →+* qbar)
  {f : MvPolynomial S k} {g : MvPolynomial S F}

/-- Compare at any archimedean place of the closure. -/
theorem conjugate (he : map ι g = f) {x : ℝ}
    (hx : ∀ e : k →+* ℂ, log (max 1 (mass (NumberField.place e) f)) ≤ x)
    (v : Emb qbar) (hv : v.base = none) :
    ∑ d ∈ (map τ g).support, v.abv ((map τ g).coeff d) ≤ exp x := by
  rcases v with ⟨b, e⟩
  change b = none at hv
  subst b
  let σ := ((show qbar →+* ℂ from e).comp τ).toRatAlgHom
  obtain ⟨ψ, _, hm⟩ := norm_eq ι he σ
  refine le_trans (le_of_eq ?_) ((le_max_right 1 _).trans
    ((log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mp (hx ψ)))
  rw [← hm, norm_eq_sum, support_map_of_injective _ τ.injective,
    support_map_of_injective _ σ.injective]
  refine sum_congr rfl fun d _ => ?_
  change ‖(show qbar →+* ℂ from e) (AddMonoidAlgebra.coeff (map τ g) d)‖ =
    ‖AddMonoidAlgebra.coeff (map σ.toRingHom g) d‖
  rw [coeff_map, coeff_map]
  rfl

omit [NumberField F] in
/-- Evaluation commutes with extending the ground field. -/
theorem map_arc (g : MvPolynomial S F) (x : S → PowerSeries F) :
    PowerSeries.map τ (eval₂ PowerSeries.C x g) =
      eval₂ PowerSeries.C (PowerSeries.map τ ∘ x) (map τ g) := by
  have he : (PowerSeries.map τ).comp PowerSeries.C = PowerSeries.C.comp τ :=
    RingHom.ext fun _ => PowerSeries.map_C ..
  rw [hom_eval₂, he, eval₂_map]
  rfl

variable [Fintype S] {w : S → ℕ} {p : Nat.Primes} {M N : ℕ} {U B L : ℝ}

/-- Scale once, descend and evaluate. The clearing estimate uses
the original integral coefficients. The mass estimate uses the
actual polynomial after scaling. -/
theorem evaluate (a : ℕ) (hB : 0 ≤ B)
    (hc : ∀ d, f.coeff d ∈ Set.range ι ∧ IsIntegral ℤ (f.coeff d))
    (hd : f.totalDegree ≤ N) (hw : ∀ d ∈ f.support, Finsupp.weight w d ≤ M)
    (hm : ∀ e : k →+* ℂ, log (max 1 (mass (NumberField.place e)
      (C ((a : k) ^ N) * f))) ≤ U)
    {x : S → PowerSeries F}
    (hx : ∀ i, Clears p (w i) (PowerSeries.C (a : qbar) * PowerSeries.map τ (x i)))
    (ha : ∀ i, Arch B L (PowerSeries.map τ (x i))) :
    ∃ g : MvPolynomial S F, map ι g = C ((a : k) ^ N) * f ∧
      Clears p M (PowerSeries.map τ (eval₂ PowerSeries.C x g)) ∧
      Arch (U + N * (1 + B)) (L + 1) (PowerSeries.map τ (eval₂ PowerSeries.C x g)) := by
  obtain ⟨b, he, hs, hi⟩ := descend ι hc
  let g := C ((a : F) ^ N) * b
  have hg : map ι g = C ((a : k) ^ N) * f := by
    unfold g
    rw [map_mul, map_C, map_pow, map_natCast, he]
  have hs' : (map τ b).support = f.support := (support_map_of_injective b τ.injective).trans hs
  have hdeg : (map τ b).totalDegree ≤ N := by
    rw [totalDegree, hs']
    exact hd
  refine ⟨g, hg, ?_, ?_⟩ <;> rw [map_arc]
  · unfold g
    rw [map_mul, map_C, map_pow, map_natCast, eval₂_mul, eval₂_C]
    refine Clears.scaled_equation (isIntegral_natCast a) hx hdeg (by rw [hs']; exact hw) ?_
    intro d
    change IsIntegral ℤ (AddMonoidAlgebra.coeff (map τ b) d)
    rw [coeff_map]
    exact (hi d).map τ.toIntAlgHom
  · refine Arch.equation hB ha ?_ (conjugate ι τ hg hm)
    unfold g
    rw [map_mul, map_C]
    exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C, zero_add] using hdeg)

end
end SectionConjecture.LogBound.Coding.GroundRows
