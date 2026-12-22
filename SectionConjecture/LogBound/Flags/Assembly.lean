import SectionConjecture.LogBound.Flags.Atlas
import SectionConjecture.LogBound.Flags.Source
import SectionConjecture.LogBound.Obstruction
import SectionConjecture.LogBound.Ranks.Cuts
import SectionConjecture.LogBound.Ranks.Rows

/-!
# Inputs to the numerical obstruction before evaluating any flag

The common length function and the geometric readings are chosen before
the evaluation request. A receiver may vary with the request, but its five
comparisons refer to a single finite law. The approximation tolerances
are chosen after the distance bounds.
-/

namespace SectionConjecture.LogBound.Flags

open Test

noncomputable section

/-- One geometric calculation, before assigning receivers. No hypothesis
about the group structure of a receiving point occurs here. -/
structure Geometry (h d R t : ℕ) (η₀ C D : ℝ) where
  α : Type
  [lattice : Lattice α]
  [orderTop : OrderTop α]
  a : Readings h d α
  costs : Ranks.Costs h d R
  η : ℝ
  interval : η₀ ≤ η ∧ η ≤ 1
  common : Ranks.Common a
  upper : Ranks.Upper a costs η
  lower : Ranks.Lower a costs η
  g : Request h d → Test → Reading
  fixed : ∀ ν μ j, j ≠ H → j ≠ V → g ν j = g μ j
  dist : ∀ ν j, (g ν j).rms ≤ D
  geometric : ∀ ν j, Geometric t C (a.lengths ν j) (g ν j)

attribute [instance] Geometry.lattice Geometry.orderTop

variable {h d R t : ℕ} {η₀ C D δ : ℝ}

/-- Equation (17.3) (`eq:comparisons`) separated by centre and sign.
The field `law` uses the three convolutions of Lemma 16.1. -/
structure Transfer (s : Geometry h d R t η₀ C D) (ν : Request h d) (δ : ℝ) where
  p : Test → Reading
  law : Law p
  anchor : ∀ j, |(p j).anchorSq - (s.g ν j).anchorSq| ≤ δ
  arc : (p H).rms ≤ (s.g ν H).rms + δ
  common : ∀ j, j ≠ H → j ≠ V → (p j).rms ≤ (s.g ν j).rms + δ
  opposite : (s.g ν V).rms ≤ (p V).rms + δ

def Construction (h d R : ℕ) (η₀ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, 1 ≤ t → ∃ D : ℝ, 0 ≤ D ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ s : Geometry h d R t η₀ C D, ∀ ν, Nonempty (Transfer s ν δ)

theorem Geometry.comparisons (s : Geometry h d R t η₀ C D)
    (tr : ∀ ν, Nonempty (Transfer s ν δ)) : s.a.Comparisons t C D δ := by
  intro ν
  obtain ⟨u⟩ := tr ν
  refine ⟨s.g ν, u.p, source (s.dist ν) (s.geometric ν), ⟨u.anchor, ?_, u.opposite⟩, u.law.realized⟩
  intro j hj
  by_cases h : j = H
  · subst j
    exact u.arc
  · exact u.common j h hj

/-- Input to Theorem 17.4 (`thm:short`). The same geometry gives
the length estimates, all digit intersections and the five comparisons. -/
theorem Construction.families (hh : 0 < h) (hc : Construction h d R η₀) :
    Families h d R η₀ := by
  obtain ⟨C, hC, time⟩ := hc
  refine ⟨C, hC, fun t ht => ?_⟩
  obtain ⟨D, hD, tol⟩ := time t ht
  refine ⟨D, hD, fun δ hδ hδ' => ?_⟩
  obtain ⟨s, tr⟩ := tol δ hδ hδ'
  exact ⟨s.α, s.lattice, s.orderTop, s.a, s.costs.charges, s.η,
    s.interval.1, s.interval.2, s.common.restrictions,
    Ranks.table hh s.interval.2 s.upper s.lower, s.comparisons tr⟩

end
end SectionConjecture.LogBound.Flags
