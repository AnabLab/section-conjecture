import SectionConjecture.LogBound.MovingGates.ChartWords

/-!
# Group a multivariate sum into homogeneous words

Trperiod 798–848. The original summation is unconditional, so
it can be grouped first by degree and then by the chosen words
within each degree. Keep the value at the origin separate.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Ground

noncomputable section

open OAI.NumberTheory.Transcendence PolyAction Filter Finset
open scoped Topology

variable {J F K : Type} [Fintype J] [Field F] [NormedField K]
  (f : MvPowerSeries J F) (ψ : F →+* K) (x : J → K)

/-- Insert the coefficients at the chosen words and zeros elsewhere. -/
def wordCoeff (j : ℕ) (s : Fin j → J) : F :=
  Function.extend index (fun d => MvPowerSeries.coeff d f) (fun _ => 0) ⟨j, s⟩

theorem wordCoeff_index (d : J →₀ ℕ) :
    wordCoeff f (index d).1 (index d).2 = MvPowerSeries.coeff d f :=
  index_injective.extend_apply _ _ d

theorem wordCoeff_zero {j : ℕ} {s : Fin j → J}
    (h : (⟨j, s⟩ : Σ j, Fin j → J) ∉ Set.range index) :
    wordCoeff f j s = 0 :=
  Function.extend_apply' _ (fun _ => 0) _ h

/-- One degree, evaluated at the local point. -/
def layer (j : ℕ) :=
  ∑ s : Fin j → J, ψ (wordCoeff f j s) * ∏ i, x (s i)

theorem layer_zero : layer f ψ x 0 = ψ (MvPowerSeries.coeff 0 f) := by
  have he : (index (0 : J →₀ ℕ)).1 = 0 := by simp [index]
  have hz : ∀ s : Fin 0 → J, wordCoeff f 0 s = MvPowerSeries.coeff 0 f := by
    intro s
    have hs : (⟨0, s⟩ : Σ j, Fin j → J) = index 0 :=
      Sigma.ext he.symm (by subsingleton)
    exact (congrArg (fun t : Σ j, Fin j → J => wordCoeff f t.1 t.2) hs).trans
      (wordCoeff_index f 0)
  simp [layer, hz]

theorem layer_sum {z : K}
    (h : HasSum (fun d => ψ (MvPowerSeries.coeff d f) * monoEval d x) z) :
    HasSum (layer f ψ x) z := by
  let g := fun s : Σ j, Fin j → J => ψ (wordCoeff f s.1 s.2) * ∏ i, x (s.2 i)
  have hg : HasSum g z := by
    refine (index_injective.hasSum_iff ?_).mp (h.congr_fun fun d => ?_)
    · rintro ⟨j, s⟩ hs
      simp only [g, wordCoeff_zero f hs, map_zero, zero_mul]
    · simp only [g, Function.comp_apply, wordCoeff_index, prod_index]
  exact hg.sigma fun j => hasSum_fintype _

theorem layer_limit {z : K}
    (h : HasSum (fun d => ψ (MvPowerSeries.coeff d f) * monoEval d x) z) :
    Tendsto (fun n => ∑ j ∈ Icc 1 n, layer f ψ x j) atTop
      (𝓝 (z - ψ (MvPowerSeries.coeff 0 f))) := by
  have ht := ((layer_sum f ψ x h).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const
    (ψ (MvPowerSeries.coeff 0 f))
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega), sum_range_one, layer_zero]

end
end SectionConjecture.LogBound.MovingGates.Radial.Ground
