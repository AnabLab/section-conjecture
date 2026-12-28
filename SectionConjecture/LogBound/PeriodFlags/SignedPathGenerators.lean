import SectionConjecture.LogBound.TorusLevels.AssignedRows
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The signed holomorphic generators of the two paths

Cycle numbers index the rows of the cohomological period matrix.
The integral path subtracts its endpoint logarithm. At the torsion
origin, the rational path displacement cancels the entire constant.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open MvPolynomial Matrix JointPlan.Centres JointPlan.Centres.PeriodMarking

namespace JointPlan.Centres.PeriodMarking

variable {h : ℕ} {e : Even h}

theorem signed_affine (Ω : Matrix (Fin h) (Fin h) ℂ) (ℓ : Fin h → ℂ) (j : Fin h) :
    ShortTranslations.affine Ωᵀ (-ℓ) j = (∑ i, C (Ω i j) * X i) - C (ℓ j) := by
  simp [ShortTranslations.affine, Matrix.mulVec, dotProduct, sub_eq_add_neg]

theorem signed_generator_of_read (m : PeriodMarking e)
    (B : (Fin h → ℝ) ≃ₗ[ℝ] (Fin (h / 2) → ℂ)) (l : Fin (h / 2) → ℂ)
    (read : ∀ (x : Fin h → ℝ) (i : Fin (h / 2)),
      eval (fun j => (x j : ℂ)) (m.coord (X (holomorphic e i))) = B x i - l i)
    (Ω : Matrix (Fin h) (Fin h) ℂ) (ℓ : Fin h → ℂ)
    (col : ∀ i j, Ω i (holomorphic e j) = B (Pi.single i 1) j)
    (row : ∀ j, ℓ (holomorphic e j) = l j) (j : Fin h) (hj : j.val < h / 2) :
    m.coord (X j) = (∑ i, C (Ω i j) * X i) - C (ℓ j) := by
  obtain ⟨a, rfl⟩ := (holomorphic_iff e j).mp hj
  have hcol (i : Fin h) : periods e B (holomorphic e a) i = Ω i (holomorphic e a) := by
    rw [col]
    simp [periods, holomorphic]
  refine MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) fun y hy => ?_
  choose x hx using fun i => hy i (Set.mem_univ i)
  rw [← show (fun i => (x i : ℂ)) = y from _root_.funext hx, read,
    ← periods_real e B x a, row]
  simp only [Matrix.mulVec, dotProduct, hcol, map_sub, map_sum, map_mul, eval_C, eval_X]

/-- Evaluate the same signed column in the cycle variable shifted by
the inverse period image of a further logarithmic displacement. -/
theorem translate_signed {Ω M : Matrix (Fin h) (Fin h) ℂ}
    (inv : Ωᵀ * M = 1) (ℓ z : Fin h → ℂ) (j : Fin h)
    (p : MvPolynomial (Fin h) ℂ)
    (hp : p = (∑ i, C (Ω i j) * X i) - C (ℓ j)) :
    aeval (fun i => X i - C ((M *ᵥ z) i)) p =
      (∑ i, C (Ω i j) * X i) - C (ℓ j + z j) := by
  have hz : (∑ i, Ω i j * (M *ᵥ z) i) = z j := by
    change (Ωᵀ *ᵥ (M *ᵥ z)) j = _
    rw [mulVec_mulVec, inv, one_mulVec]
  rw [hp, map_sub, map_sum, aeval_C, algebraMap_eq]
  simp only [map_mul, aeval_C, algebraMap_eq, aeval_X, mul_sub, Finset.sum_sub_distrib]
  have hsum : (∑ i, C (Ω i j) * C ((M *ᵥ z) i) : MvPolynomial (Fin h) ℂ) = C (z j) := by
    simpa only [map_sum, map_mul] using
      congrArg (C : ℂ →+* MvPolynomial (Fin h) ℂ) hz
  rw [hsum, map_add]
  abel

end JointPlan.Centres.PeriodMarking

namespace TorusSamples.Reserved.Paths

variable {h : ℕ} (p : Paths h) (e : Even h)

theorem signed_generator (arc : Bool) (Ω : Matrix (Fin h) (Fin h) ℂ) (ℓ : Fin h → ℂ)
    (col : ∀ i j, Ω i (holomorphic e j) = p.basis arc (Pi.single i 1) j)
    (row : ∀ j, ℓ (holomorphic e j) = if arc then 0 else p.log false j)
    (j : Fin h) (hj : j.val < h / 2) :
    (p.marking e arc).coord (X j) = (∑ i, C (Ω i j) * X i) - C (ℓ j) := by
  refine signed_generator_of_read _ (p.basis arc) (fun i => if arc then 0 else p.log false i)
    ?_ Ω ℓ col row j hj
  intro x i
  cases arc with
  | false => exact pair_common e p.numerator (n := p.multiple) p.basis p.log p.lower x i
  | true =>
    simpa only [TorusSamples.Reserved.Paths.marking, ite_true, sub_zero] using
      pair_arc e p.numerator p.basis p.log p.lower p.nonzero p.period x i

/-- An untranslated arc marking only accepts zero holomorphic constants. -/
theorem arc_row_zero (Ω : Matrix (Fin h) (Fin h) ℂ) (ℓ : Fin h → ℂ)
    (j : Fin h) (hj : j.val < h / 2)
    (eq : (p.marking e true).coord (X j) = (∑ i, C (Ω i j) * X i) - C (ℓ j)) :
    ℓ j = 0 := by
  have h₀ := p.arc_zero e j hj
  rw [eq] at h₀
  simpa using h₀

end TorusSamples.Reserved.Paths

namespace MarkedLimits.BoxLogs

variable {g N M : ℕ} {B : Trace.Basis g} {reads : Trace.Space g → Trace.Space g → Prop}
    (logs : BoxLogs g N M B reads) {m : Bool → PeriodMarking (even_two_mul g)}

theorem signed_generator (read : logs.Read m) (arc : Bool)
    (Ω : Matrix (Fin (2 * g)) (Fin (2 * g)) ℂ) (ℓ : Fin (2 * g) → ℂ)
    (col : ∀ i j, Ω i (holomorphic (even_two_mul g) j) = fromBox B (Pi.single i 1) j)
    (row : ∀ j, ℓ (holomorphic (even_two_mul g) j) =
      if arc then 0 else logFromBox (N • logs.rootLog) j)
    (j : Fin (2 * g)) (hj : j.val < 2 * g / 2) :
    (m arc).coord (X j) = (∑ i, C (Ω i j) * X i) - C (ℓ j) := by
  refine signed_generator_of_read _ (fromBox B)
    (fun i => if arc then 0 else logFromBox (N • logs.rootLog) i) ?_ Ω ℓ col row j hj
  intro x i
  cases arc with
  | false => exact (read x i).1
  | true => simpa only [ite_true, sub_zero] using (read x i).2

theorem signed_arc_sample (read : logs.Read m)
    {Ω inv : Matrix (Fin (2 * g)) (Fin (2 * g)) ℂ} (back : Ωᵀ * inv = 1)
    (col : ∀ i j, Ω i (holomorphic (even_two_mul g) j) = fromBox B (Pi.single i 1) j)
    (z : Fin (2 * g) → ℂ) (j : Fin (2 * g)) (hj : j.val < 2 * g / 2) :
    aeval (fun i => X i - C ((inv *ᵥ z) i)) ((m true).coord (X j)) =
      (∑ i, C (Ω i j) * X i) - C (z j) := by
  simpa only [Pi.zero_apply, zero_add] using translate_signed back 0 z j _
    (logs.signed_generator read true Ω 0 col (fun _ => rfl) j hj)

end MarkedLimits.BoxLogs
end SectionConjecture.LogBound
