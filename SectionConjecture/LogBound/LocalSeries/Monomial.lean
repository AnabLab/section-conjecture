import SectionConjecture.LogBound.LocalSeries.OnDisk

/-!
# Substituted monomials on a smaller disk

Trperiod 779–855. If all the inner functions have bound a, every
substituted term has the same bound as the outer series at radius a.
The value of each such term is the corresponding monomial in the
values of the inner functions.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSeries

noncomputable section

open InverseChart MvPowerSeries Finset OAI.NumberTheory.Transcendence.PolyAction

variable {k K J T : Type} [Field k] [NormedField K] [IsUltrametricDist K]
  {ψ : k →+* K} {r a B : ℝ} {f : MvPowerSeries J k}
  {u : J → MvPowerSeries T k} {x : T → K} {y : J → K}

theorem product (hr : 0 < r) (v : J → MvPowerSeries T k) (b : J → ℝ)
    (h : ∀ j, OnDisk ψ r (b j) (v j)) (s : Finset J) :
    OnDisk ψ r (∏ j ∈ s, b j) (∏ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (OnDisk.one (r := r) (ψ := ψ) (J := T))
  | @insert j s hj ih => rw [prod_insert hj, prod_insert hj]; exact (h j).mul ih hr

theorem eval_pow {g : MvPowerSeries T k} {z : K} (h : Evaluates ψ x g z) (n : ℕ) :
    Evaluates ψ x (g ^ n) (z ^ n) := by
  induction n with
  | zero => simpa using (Evaluates.const (ψ := ψ) (x := x) 1)
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem eval_product (v : J → MvPowerSeries T k) (z : J → K)
    (h : ∀ j, Evaluates ψ x (v j) (z j)) (s : Finset J) :
    Evaluates ψ x (∏ j ∈ s, v j) (∏ j ∈ s, z j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Evaluates.const (ψ := ψ) (x := x) 1)
  | @insert j s hj ih => rw [prod_insert hj, prod_insert hj]; exact (h j).mul ih

/-- One term of the outer series after formal substitution. -/
def term (f : MvPowerSeries J k) (u : J → MvPowerSeries T k) (d : J →₀ ℕ) :
    MvPowerSeries T k := C (coeff d f) * monoEval d u

theorem term_bound (hr : 0 < r) (hf : OnDisk ψ a B f) (hu : ∀ j, OnDisk ψ r a (u j))
    (d : J →₀ ℕ) : OnDisk ψ r B (term f u d) := by
  have hp : OnDisk ψ r (a ^ d.degree) (monoEval d u) := by
    change OnDisk ψ r (a ^ (∑ i ∈ d.support, d i)) (monoEval d u)
    rw [← Finset.prod_pow_eq_pow_sum]
    exact product hr _ _ (fun i => (hu i).pow hr (d i)) d.support
  exact ((OnDisk.const _).mul hp hr).enlarge (hf d)

theorem term_value (hu : ∀ j, Evaluates ψ x (u j) (y j)) (d : J →₀ ℕ) :
    Evaluates ψ x (term f u d) (ψ (coeff d f) * monoEval d y) :=
  (Evaluates.const _).mul (eval_product _ _ (fun j => eval_pow (hu j) (d j)) d.support)

end
end SectionConjecture.LogBound.LocalSeries
