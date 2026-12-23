import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# The continuous tests in the orbit argument

Lemma 23.2 (`lem:orbit`). Uniform approximation on the torus suffices
even though the geometric tests depend on the cloud limit. Use the
product of normalized Haar measures throughout.
-/

open Filter Topology MeasureTheory UnitAddTorus

namespace SectionConjecture.LogBound.Flags.PhaseTests

noncomputable section

/-- Normalized product measure on the private torus. -/
abbrev law (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

variable {d : ℕ}

/-- The convergence needed by `Flags.Errors`, from every starting point. -/
def Averages (v : UnitAddTorus (Fin d)) : Prop :=
  ∀ (w : UnitAddTorus (Fin d)) (f : UnitAddTorus (Fin d) → ℝ), Continuous f →
    Tendsto (fun N : ℕ => (∑ i : Fin N, f (w + i.val • v)) / N)
      atTop (𝓝 (∫ z, f z ∂law d))

/-- Continuous functions on the torus are integrable for `law d`. -/
private lemma integrable_law (g : C(UnitAddTorus (Fin d), ℂ)) : Integrable g (law d) :=
  integrableOn_univ.mp (g.continuous.continuousOn.integrableOn_compact isCompact_univ)

/-- A nonconstant character has integral zero. -/
private lemma integral_mFourier {m : Fin d → ℤ} (hm : m ≠ 0) : ∫ z, mFourier m z ∂law d = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra hc
    exact hm (funext fun i => not_not.mp fun h => hc ⟨i, h⟩)
  simp only [mFourier, ContinuousMap.coe_mk]
  rw [integral_fintype_prod_eq_prod (fun i x => fourier (m i) x)]
  exact Finset.prod_eq_zero (Finset.mem_univ j)
    (integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index hj one_pos))

private lemma mFourier_add_apply (m : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) :
    mFourier m (x + y) = mFourier m x * mFourier m y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- Orbit averages of a complex test. -/
private def avg (v w : UnitAddTorus (Fin d)) (g : UnitAddTorus (Fin d) → ℂ) (N : ℕ) : ℂ :=
  (∑ i : Fin N, g (w + i.val • v)) / N

private lemma lipschitz_avg (v w : UnitAddTorus (Fin d)) (N : ℕ) :
    LipschitzWith 1 (fun g : C(UnitAddTorus (Fin d), ℂ) => avg v w g N) := by
  refine LipschitzWith.of_dist_le_mul fun g h => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [avg]
  · have : avg v w g N - avg v w h N = (∑ i : Fin N, (g - h) (w + i.val • v)) / N := by
      simp [avg, sub_div, Finset.sum_sub_distrib]
    rw [this, norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hN)]
    calc ‖∑ i : Fin N, (g - h) (w + i.val • v)‖ ≤ ∑ _i : Fin N, ‖g - h‖ :=
          norm_sum_le_of_le _ fun i _ => (g - h).norm_coe_le_norm _
      _ = ‖g - h‖ * N := by simp [mul_comm]

private lemma lipschitz_integral :
    LipschitzWith 1 (fun g : C(UnitAddTorus (Fin d), ℂ) => ∫ z, g z ∂law d) := by
  refine LipschitzWith.of_dist_le_mul fun g h => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← integral_sub (integrable_law g) (integrable_law h)]
  calc ‖∫ z, g z - h z ∂law d‖ ≤ ‖g - h‖ * (law d).real Set.univ :=
        norm_integral_le_of_norm_le_const
          (Eventually.of_forall fun z => (g - h).norm_coe_le_norm z)
    _ = ‖g - h‖ := by simp

/-- The complex tests whose orbit averages from `w` converge to the integral. -/
private def goodSet (v w : UnitAddTorus (Fin d)) : Submodule ℂ C(UnitAddTorus (Fin d), ℂ) where
  carrier := {g | Tendsto (avg v w g) atTop (𝓝 (∫ z, g z ∂law d))}
  add_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    convert hg.add hh using 1
    · ext N
      simp [avg, Finset.sum_add_distrib, add_div]
    · simp only [ContinuousMap.coe_add, Pi.add_apply]
      rw [integral_add (integrable_law g) (integrable_law h)]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, ContinuousMap.coe_zero, Pi.zero_apply, integral_zero]
    refine tendsto_const_nhds.congr fun N => ?_
    simp [avg]
  smul_mem' c g hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    convert hg.const_mul c using 1
    · ext N
      simp only [avg, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, mul_div_assoc]
    · simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul c]

private lemma isClosed_goodSet (v w : UnitAddTorus (Fin d)) :
    IsClosed (goodSet v w : Set C(UnitAddTorus (Fin d), ℂ)) :=
  (LipschitzWith.uniformEquicontinuous (fun N (g : C(UnitAddTorus (Fin d), ℂ)) => avg v w g N) 1
    (lipschitz_avg v w)).equicontinuous.isClosed_setOfPred_tendsto lipschitz_integral.continuous

/-- Lemma 23.2 (`lem:orbit`), passage from the test on characters
to arbitrary continuous costs. Use Mathlib's
`UnitAddTorus.span_mFourier_closure_eq_top` and translation invariance
of the integral. The character condition is on the increment orbit. -/
theorem of_characters {v : UnitAddTorus (Fin d)}
    (h : ∀ m : Fin d → ℤ, m ≠ 0 →
      Tendsto (fun N : ℕ => (∑ i : Fin N, mFourier m (i.val • v)) / (N : ℂ))
        atTop (𝓝 0)) : Averages v := by
  intro w f hf
  have hchar : ∀ m, mFourier m ∈ goodSet v w := by
    intro m
    show Tendsto _ _ _
    rcases eq_or_ne m 0 with rfl | hm
    · rw [mFourier_zero]
      simp only [ContinuousMap.coe_one, Pi.one_apply, integral_const,
        probReal_univ]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN)
      simp [avg, this]
    · rw [integral_mFourier hm]
      have := (h m hm).const_mul (mFourier m w)
      rw [mul_zero] at this
      refine this.congr fun N => ?_
      simp [avg, mFourier_add_apply, ← Finset.mul_sum, mul_div_assoc]
  have htop : ⊤ ≤ goodSet v w := by
    rw [← span_mFourier_closure_eq_top]
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_goodSet v w)
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hchar)
  set g : C(UnitAddTorus (Fin d), ℂ) := ⟨fun z => (f z : ℂ), by fun_prop⟩
  have hg : Tendsto (avg v w g) atTop (𝓝 (∫ z, g z ∂law d)) := htop Submodule.mem_top
  have := (Complex.continuous_re.tendsto _).comp hg
  convert this using 1
  · ext N
    simp [avg, g]
  · simp only [g, ContinuousMap.coe_mk]
    rw [integral_complex_ofReal, Complex.ofReal_re]

end

end SectionConjecture.LogBound.Flags.PhaseTests
