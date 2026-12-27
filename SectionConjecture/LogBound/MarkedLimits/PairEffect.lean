import SectionConjecture.LogBound.MarkedLimits.FullPair

/-!
# The full period generators in the joint jet algebra

Trperiod 1046–1096 and the scalar table in Lemma 17.1. The
common branch starts at its assigned logarithm. The arc logarithm
is already translated by the torsion value. The same substitution
acts on every request degree and on the actual point jets.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedLimits.BoxLogs

noncomputable section

open MvPolynomial Matrix JointPlan.Centres JointPlan.Centres.PeriodMarking Equations.Jet

variable {g N M : ℕ} {B : Trace.Basis g} {reads : Trace.Space g → Trace.Space g → Prop}
  (logs : BoxLogs g N M B reads)

local notation "ev" => even_two_mul g
local notation "graded" => periods ev (fromBox B)

/-- The affine period basis is read by a product of linear forms
after the common subtraction. The target may be any jet algebra. -/
theorem eval_basis (v : Fin (2 * g) → ℂ)
    (hv : ∀ i, (graded *ᵥ v) (holomorphic ev i) = logFromBox (N • logs.rootLog) i)
    {R : Type} [CommRing R] [Algebra ℂ R] {d : ℕ}
    (b : Bool) (x : Fin (2 * g) → R) (ν : Request (2 * g) d) :
    let m := (logs.paths (lifts B v)).marking ev b
    let shift := if b then 0 else v
    aeval x (polynomial ((m.coefficients d).basis ν)) =
      ∏ i, (∑ j, graded i j • (x j - algebraMap ℂ R (shift j))) ^ ν.exp i := by
  intro m shift
  change aeval x (polynomial (periodBasis d m.coord m.degree ν)) = _
  rw [polynomial_periodBasis, logs.eval_pair v hv b]
  have hm : monomial (Finsupp.equivFunOnFinite.symm ν.exp) (1 : ℂ) =
      ∏ j, (X j : MvPolynomial (Fin (2 * g)) ℂ) ^ ν.exp j := by
    rw [monomial_eq, map_one, one_mul]
    exact Finsupp.prod_fintype _ _ (fun j => pow_zero (X j))
  rw [hm]
  simp only [map_prod, map_pow, aeval_X, shift]

variable {σ ρ : Type} {n : ℕ} (L : RelativeLog σ ρ n (2 * g))

/-- The base value is a constant in the ambient jet ring. Removing
it before the inverse period matrix gives the same jet as subtracting
the constant displacement afterwards. -/
theorem argument_sub (c : Fin (2 * g) → ℂ) (b : Bool) (j : Fin (2 * g)) :
    let k := if b then 0 else c
    let v := if b then 0 else L.inversePeriods *ᵥ c
    L.argument j - algebraMap ℂ _ (v j) =
      ∑ i, L.inversePeriods j i •
        (L.endpoint (L.log i) - L.lie i - algebraMap ℂ _ (k i)) := by
  intro k v
  have h : v = L.inversePeriods *ᵥ k := by cases b <;> simp [v, k]
  rw [h]
  simp only [RelativeLog.argument, Matrix.mulVec, dotProduct, map_sum, map_mul,
    smul_sub, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Algebra.smul_def]

/-- In the table's period column one can first subtract the ordinary
logarithm and then apply the inverse periods and the graded marking.
At the arc no second torsion constant has to be subtracted. -/
theorem relative_basis {d : ℕ} (c : Fin (2 * g) → ℂ)
    (hc : ∀ i, (graded *ᵥ (L.inversePeriods *ᵥ c)) (holomorphic ev i) =
      logFromBox (N • logs.rootLog) i)
    (b : Bool) (ν : Request (2 * g) d) :
    let m := (logs.paths (lifts B (L.inversePeriods *ᵥ c))).marking ev b
    let k := if b then 0 else c
    aeval L.argument (polynomial ((m.coefficients d).basis ν)) =
      ∏ i, (∑ j, graded i j • (∑ l, L.inversePeriods j l •
        (L.endpoint (L.log l) - L.lie l - algebraMap ℂ _ (k l)))) ^ ν.exp i := by
  intro m k
  rw [logs.eval_basis _ hc b]
  simp only [argument_sub L c b, k]

end
end SectionConjecture.LogBound.MarkedLimits.BoxLogs
