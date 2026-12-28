import SectionConjecture.LogBound.PlaneAnchor.TrialPartition
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ConstantRank

/-!
# A finite collection of projection directions for the measured periods

A nonzero value of the direction test at each complex mark suffices.
The directions used in the charts can be chosen in the natural numbers,
and the costs of their inverse denominators use the original growth budget.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Matrix OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable [GeometricPeriods.Tin] {H : Hall}

private theorem direction_sum (test : Polynomial H.A)
    (good : ∀ s, ∃ z : ℂ, (test.map (H.eval s)).eval z ≠ 0) :
    ∃ c : ℕ →₀ H.A, (c.sum fun i a => a * test.eval (i : H.A)) = 1 := by
  let a (i : ℕ) := test.eval (i : H.A)
  have cover : Ideal.span (Set.range a) = ⊤ := by
    apply Hall.eval_span
    intro s
    obtain ⟨z, hz⟩ := good s
    by_contra! h
    have zero : test.map (H.eval s) = 0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
      rintro _ ⟨i, rfl⟩
      change (test.map (H.eval s)).eval (i : ℂ) = Polynomial.eval _ 0
      rw [Polynomial.eval_zero, ← map_natCast (H.eval s), Polynomial.eval_map_apply]
      exact h (a i) ⟨i, rfl⟩
    exact hz (by rw [zero, Polynomial.eval_zero])
  apply Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp
  change (1 : H.A) ∈ Ideal.span (Set.range a)
  rw [cover]
  trivial

/-- Pass from a chart with a paid direction test to a spanning test on
the original parameter space. Neither the chart nor its direction depends
on a choice of period matrix rows. -/
theorem projection_trials {X n : Type} [SACoord X] [TopologicalSpace X]
    [SASpace Set.univ X] [DecidableEq n] [Fintype n]
    (test : Polynomial H.A) (good : ∀ s, ∃ z : ℂ, (test.map (H.eval s)).eval z ≠ 0)
    (x : X → H.Mark) (sx : SemialgebraicMark x)
    (g : Growth X) (m : g.marks x) (P : X → GL n ℂ)
    (chart : ∀ (i : ℕ) (U : X → Prop), SA Set.univ U →
      (∀ t, U t → H.eval (x t) (test.eval (i : H.A)) ≠ 0) →
      (alongMap g (Subtype.val : Subtype U → X)).Bound
        (fun t => (H.eval (x t.val) (test.eval (i : H.A)))⁻¹) →
      Nonempty (Trials (alongMap g (Subtype.val : Subtype U → X)) (fun t => P t.val))) :
    Nonempty (Trials g P) := by
  classical
  obtain ⟨c, one⟩ := direction_sum test good
  refine trial_partition (ι := ↥c.support) g P
    (fun i t => H.eval (x t) (test.eval (i.val : H.A)))
    (fun i t => H.eval (x t) (c i.val))
    (fun i => sx _) (fun i => sx _) (fun i => m _) ?_ (fun i => chart i.val)
  intro t
  have h := congrArg (H.eval (x t)) one
  rw [Finsupp.sum, ← Finset.sum_attach, map_sum, map_one] at h
  simpa only [Finset.attach_eq_univ, map_mul, mul_comm] using h

end SectionConjecture.LogBound.PlaneAnchor
