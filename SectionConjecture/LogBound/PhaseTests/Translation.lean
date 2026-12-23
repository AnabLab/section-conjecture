import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# A single translation for the private phases

Lemma 23.2 (`lem:orbit`), first paragraph of the proof. The number
of circles is fixed at a given scale. The translation is chosen
before the cloud, its ultrafilter and the tests to be applied.
-/

open Filter Topology MeasureTheory UnitAddTorus

namespace SectionConjecture.LogBound.Flags.PhaseTests

noncomputable section

/-- No nonconstant character is fixed by this translation. -/
def Nonresonant {d : ℕ} (v : UnitAddTorus (Fin d)) : Prop :=
  ∀ m : Fin d → ℤ, m ≠ 0 → mFourier m v ≠ 1

/-- For a nonzero `m`, only finitely many reals `x` make `∑ m i x ^ (i + 1)` an
integer `n`: they are roots of a nonzero polynomial. -/
private lemma finite_setOf_sum_eq {d : ℕ} {m : Fin d → ℤ} (hm : m ≠ 0) (n : ℤ) :
    {x : ℝ | ∑ i, (m i : ℝ) * x ^ (i.val + 1) = n}.Finite := by
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra hc
    exact hm (funext fun i => not_not.mp fun h => hc ⟨i, h⟩)
  set p : Polynomial ℝ :=
    ∑ i : Fin d, Polynomial.C (m i : ℝ) * Polynomial.X ^ (i.val + 1) - Polynomial.C (n : ℝ)
  have hp : p ≠ 0 := by
    intro hp
    have := congrArg (fun p => Polynomial.coeff p (j.val + 1)) hp
    simp only [p, Polynomial.coeff_sub, Polynomial.coeff_C_succ, sub_zero,
      Polynomial.coeff_zero] at this
    simp [Polynomial.finsetSum_coeff, Fin.val_inj] at this
    exact hj this
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun x hx => ?_
  simp only [Set.mem_ofPred_eq] at hx
  simp [p, Polynomial.eval_finsetSum, hx]

/-- Lemma 23.2 (`lem:orbit`), existence of a translation with
rationally independent coordinates together with 1. One approach
is to avoid the countably many proper kernels of characters by
Baire on the connected torus. The case of no circles is allowed. -/
theorem exists_nonresonant (d : ℕ) : ∃ v : UnitAddTorus (Fin d), Nonresonant v := by
  set B : Set ℝ := ⋃ mn : {mn : (Fin d → ℤ) × ℤ // mn.1 ≠ 0},
    {x : ℝ | ∑ i, (mn.1.1 i : ℝ) * x ^ (i.val + 1) = mn.1.2}
  have hB : B.Countable := Set.countable_iUnion fun mn => (finite_setOf_sum_eq mn.2 _).countable
  obtain ⟨α, hα⟩ : ∃ α, α ∉ B := by
    by_contra hc
    push Not at hc
    have h0 := hB.measure_zero volume
    rw [Set.eq_univ_of_forall hc, Real.volume_univ] at h0
    exact ENNReal.top_ne_zero h0
  refine ⟨fun i => ((α ^ (i.val + 1) : ℝ) : AddCircle (1 : ℝ)), fun m hm h1 => ?_⟩
  have key : mFourier m (fun i => ((α ^ (i.val + 1) : ℝ) : AddCircle (1 : ℝ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (m i : ℝ) * α ^ (i.val + 1) : ℝ) : ℂ)) := by
    simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
    rw [← Complex.exp_sum]
    push_cast
    rw [Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  rw [key, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hS : (∑ i, (m i : ℝ) * α ^ (i.val + 1)) = n := by
    have h2 : (2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((∑ i, (m i : ℝ) * α ^ (i.val + 1) : ℝ) : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ h2
      rw [hn]
      ring
    exact_mod_cast this
  exact hα (Set.mem_iUnion.mpr ⟨⟨(m, n), hm⟩, hS⟩)

end

end SectionConjecture.LogBound.Flags.PhaseTests
