import SectionConjecture.LogBound.InverseChart.Evaluation
import Mathlib.RingTheory.Adjoin.Basic

/-!
# An actual chart point from convergent coordinates

Trperiod 779–855. Convergence on the generating list suffices.
The equations and the parameter identities are preserved because
evaluation is an algebra homomorphism on the series that converge.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open MvPowerSeries

variable {k R K J σ : Type} [Field k] [CommRing R] [Algebra k R]
  [NormedField K] [IsUltrametricDist K] [Algebra k K]
  {u : σ → R} {f : R →ₐ[k] MvPowerSeries J k} {x : J → K}

theorem evaluate_point (hu : Algebra.adjoin k (Set.range u) = ⊤)
    (h : ∀ i, ∃ y, Evaluates (algebraMap k K) x (f (u i)) y) :
    ∃ y : R →ₐ[k] K, ∀ a, Evaluates (algebraMap k K) x (f a) (y a) := by
  have he (a : R) : ∃ y, Evaluates (algebraMap k K) x (f a) y := by
    have ha : a ∈ Algebra.adjoin k (Set.range u) := by simp [hu]
    induction ha using Algebra.adjoin_induction with
    | mem _ hr =>
      obtain ⟨i, rfl⟩ := hr
      exact h i
    | algebraMap r =>
      rw [AlgHom.commutes]
      exact ⟨_, Evaluates.const r⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨a, ha⟩ := ha
      obtain ⟨b, hb⟩ := hb
      rw [map_add]; exact ⟨_, ha.add hb⟩
    | mul _ _ _ _ ha hb =>
      obtain ⟨a, ha⟩ := ha
      obtain ⟨b, hb⟩ := hb
      rw [map_mul]; exact ⟨_, ha.mul hb⟩
  choose y hy using he
  have hc (r : k) : y (algebraMap k R r) = algebraMap k K r := by
    refine (hy _).unique ?_
    rw [AlgHom.commutes]
    exact Evaluates.const r
  exact ⟨{
    toFun := y
    map_zero' := by simpa only [map_zero] using hc 0
    map_one' := by simpa only [map_one] using hc 1
    map_add' := fun a b => (hy _).unique (by rw [map_add]; exact (hy a).add (hy b))
    map_mul' := fun a b => (hy _).unique (by rw [map_mul]; exact (hy a).mul (hy b))
    commutes' := hc }, hy⟩

end
end SectionConjecture.LogBound.InverseChart
