import SectionConjecture.LogBound.PlaneAnchor.RootBound

/-!
# Growth of sheet values and reciprocal vertical derivatives

This file proves step C2.9 of the comb argument in §3 of the plan on issue #2721
(issue #3420): one power bounds every root and every reciprocal derivative.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open OAI.AlgebraicGeometry.ZilberPink.Coefficients

/-- A monic polynomial with a full list of distinct roots is their linear-factor product. -/
private theorem SheetGrowth.eq_prod {d : ℕ} (P : Polynomial ℂ) (hd : P.natDegree = d)
    (hm : P.Monic) (y : Fin d → ℂ) (hy : ∀ i, P.IsRoot (y i))
    (hinj : Function.Injective y) :
    P = ∏ i, (Polynomial.X - Polynomial.C (y i)) := by
  classical
  have hdiv : (∏ i, (Polynomial.X - Polynomial.C (y i))) ∣ P := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) (fun i _ ↦ ?_)
    · exact Polynomial.pairwise_coprime_X_sub_C hinj hij
    · exact Polynomial.dvd_iff_isRoot.mpr (hy i)
  have hdeg : P.natDegree ≤ (∏ i, (Polynomial.X - Polynomial.C (y i))).natDegree := by
    simp [hd]
  simpa [hm.leadingCoeff] using
    Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
      (Polynomial.monic_prod_X_sub_C y Finset.univ) hdiv hdeg

/-- At one listed root the derivative is the product of the other differences. -/
private theorem SheetGrowth.derivative_eval_prod {d : ℕ} (y : Fin d → ℂ) (i : Fin d) :
    (∏ j, (Polynomial.X - Polynomial.C (y j))).derivative.eval (y i) =
      ∏ j ∈ Finset.univ.erase i, (y i - y j) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j ↦ Polynomial.X - Polynomial.C (y j)) (Finset.mem_univ i)]
  simp [Polynomial.derivative_mul, Polynomial.eval_prod]

/-- From the reciprocal discriminant to all sheet values and reciprocal
derivatives at once. No continuity or ordering of roots is assumed. -/
theorem sheet_growth {T : Type} (g : Growth T) {d : ℕ}
    (F : T → Polynomial ℂ) (hd : ∀ t, (F t).natDegree = d)
    (hm : ∀ t, (F t).Monic)
    (hc : ∀ i ≤ d, g.Bound (fun t => (F t).coeff i))
    (y : T → Fin d → ℂ) (hy : ∀ t i, (F t).IsRoot (y t i))
    (inj : ∀ t, Function.Injective (y t))
    (hi : g.Bound (fun t =>
      (∏ ij : {ij : Fin d × Fin d // ij.1 ≠ ij.2}, (y t ij.val.1 - y t ij.val.2))⁻¹)) :
    ∃ k : ℕ, ∀ (t : T) (v : ℂ), (F t).IsRoot v →
      (F t).derivative.eval v ≠ 0 ∧ ‖v‖ ≤ g.base t ^ k ∧
        ‖((F t).derivative.eval v)⁻¹‖ ≤ g.base t ^ k := by
  classical
  have hr : ∀ i, g.Bound (fun t ↦ y t i) := by
    intro i
    refine root_bound g d F hd (fun t ↦ ?_) hc ?_ (fun t ↦ y t i) (fun t ↦ hy t i)
    · simp [(hm t).leadingCoeff]
    · exact (Growth.const (g := g) (1 : ℂ)).congr (fun t ↦ by simp [(hm t).leadingCoeff])
  have hb : ∀ ij : {ij : Fin d × Fin d // ij.1 ≠ ij.2},
      g.Bound (fun t ↦ y t ij.val.1 - y t ij.val.2) := by
    intro ij
    obtain ⟨k, hk⟩ := hr ij.val.2
    simpa only [sub_eq_add_neg] using
      (hr ij.val.1).add (show g.Bound (fun t ↦ -y t ij.val.2) from
        ⟨k, fun t ↦ (norm_neg _).trans_le (hk t)⟩)
  have hn : ∀ t, (∏ ij : {ij : Fin d × Fin d // ij.1 ≠ ij.2},
      (y t ij.val.1 - y t ij.val.2)) ≠ 0 := by
    intro t
    exact Finset.prod_ne_zero_iff.mpr (fun ij _ ↦ sub_ne_zero.mpr ((inj t).ne ij.property))
  obtain ⟨e, he⟩ := inverse_factors g
    (fun (ij : {ij : Fin d × Fin d // ij.1 ≠ ij.2}) t ↦
      y t ij.val.1 - y t ij.val.2) hb hn hi
  have hdv : ∀ t i, (F t).derivative.eval (y t i) =
      ∏ j ∈ Finset.univ.erase i, (y t i - y t j) := by
    intro t i
    rw [SheetGrowth.eq_prod (F t) (hd t) (hm t) (y t) (hy t) (inj t)]
    exact SheetGrowth.derivative_eval_prod (y t) i
  have hdne : ∀ t i, (F t).derivative.eval (y t i) ≠ 0 := by
    intro t i
    rw [hdv]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr ((inj t).ne (Finset.ne_of_mem_erase hj).symm)
  have hdi : ∀ i, g.Bound (fun t ↦ ((F t).derivative.eval (y t i))⁻¹) := by
    intro i
    have hp : g.Bound (fun t ↦ ∏ j ∈ Finset.univ.erase i, (y t i - y t j)⁻¹) :=
      Growth.prod fun j hj ↦ ⟨e, fun t ↦ he t ⟨(i, j), (Finset.ne_of_mem_erase hj).symm⟩⟩
    exact hp.congr fun t ↦ by rw [hdv, Finset.prod_inv_distrib]
  choose a ha using hr
  choose b hbi using hdi
  refine ⟨Finset.univ.sup a + Finset.univ.sup b, ?_⟩
  intro t v hv
  have hprod : ∏ i, (v - y t i) = 0 := by
    simpa [Polynomial.IsRoot, SheetGrowth.eq_prod (F t) (hd t) (hm t) (y t) (hy t)
      (inj t), Polynomial.eval_prod] using hv
  obtain ⟨i, _, hvi⟩ := Finset.prod_eq_zero_iff.mp hprod
  rw [sub_eq_zero.mp hvi]
  refine ⟨hdne t i, (ha i t).trans ?_, (hbi i t).trans ?_⟩
  · exact pow_le_pow_right₀ (g.one t)
      ((Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_add_right _ _))
  · exact pow_le_pow_right₀ (g.one t)
      ((Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_add_left _ _))

end SectionConjecture.LogBound.PlaneAnchor.Comb
