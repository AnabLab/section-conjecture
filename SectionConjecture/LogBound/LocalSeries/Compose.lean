import SectionConjecture.LogBound.LocalSeries.Columns
import SectionConjecture.LogBound.LocalSeries.Convergence
import SectionConjecture.LogBound.LocalSeries.FibreSum

/-!
# Substitution agrees with evaluation on smaller disks

Trperiod 779–855. The bound for each substituted term permits
interchanging the sums over input and output multi-indices. The
point at which the outer series is evaluated can be supplied by
the geometric addition formula.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSeries

open InverseChart MvPowerSeries OAI.NumberTheory.Transcendence.PolyAction

variable {k K J T : Type} [Field k] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Fintype T] {ψ : k →+* K} {r a B : ℝ} {f : MvPowerSeries J k}
  {u : J → MvPowerSeries T k} {x : T → K} {y : J → K} {z : K}

theorem compose (hs : HasSubst u) (hf : OnDisk ψ a B f)
    (hu : ∀ j, OnDisk ψ r a (u j)) (hx : ‖x‖ < r)
    (hy : ∀ j, Evaluates ψ x (u j) (y j)) (hz : Evaluates ψ y f z) :
    Evaluates ψ x (subst u f) z := by
  have hr := (norm_nonneg _).trans_lt hx
  have hp : Summable (pair ψ x f u) := by
    refine summable_pairs (geometric hx B) (fun p => ?_) (finite_column ψ x f hs)
    exact (term_bound hr hf hu p.1).estimate hr p.2
  exact exchange hp (fun d => term_value hy d) (column ψ x f hs) hz

end SectionConjecture.LogBound.LocalSeries
