import SectionConjecture.LogBound.ReceiverCost.Labels

/-!
# Cost of the chosen ground embedding

Proposition 12.1 (`prop:two`) and §23.8. At infinity
condition on the fixed ground embedding. Its cost is the
ground degree, even when the ambient field is infinite.
-/

namespace SectionConjecture.LogBound.ReceiverCost

noncomputable section
open MeasureTheory ProbabilityTheory
open OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts Arith
open scoped EmbeddingLaw

variable {K F : Type} [Field K] [NumberField K]
  [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
  (i : K →+* F) (u : K →+* ℂ)

/-- The base embedding at the complex place. -/
def ground : Event (sky K none) where
  set := {u}
  measurable := measurableSet_singleton u
  pos := by
    rw [Measure.real, sky_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    exact inv_pos.mpr (by exact_mod_cast Module.finrank_pos)

/-- Normalization of the chosen ground embedding. -/
theorem ground_loss : (ground u).loss = Module.finrank ℚ K := by
  rw [Event.loss, ground, Measure.real, sky_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, inv_inv]

/-- Prescribe the extension of that embedding but no further
restriction on the coefficient field. -/
def extending : Event (sky F none) := (ground u).pull (sky_pull none i)

/-- The loss at infinity is independent of the ambient field. -/
theorem extending_loss : (extending i u).loss = Module.finrank ℚ K := by
  rw [extending, Event.pull_loss, ground_loss]

/-- Almost every sampled embedding gives exactly the prescribed
ground coefficients. -/
theorem extending_eq :
    ∀ᵐ σ ∂ProbabilityTheory.cond (sky F none) (extending i u).set, σ.comp i = u :=
  ae_cond_mem (extending i u).measurable

/-- Restricting to any intermediate algebraic data preserves the
conditional embedding law. -/
theorem extending_restrict {L : Type} [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] (j : F →+* L) :
    MeasurePreserving (fun σ => σ.comp j)
      (ProbabilityTheory.cond (sky L none) (extending (j.comp i) u).set)
      (ProbabilityTheory.cond (sky F none) (extending i u).set) :=
  (extending i u).conditional (sky_pull _ j)

variable {I J : Type} [MeasurableSpace I] [Fintype J]
  {X : J → Type} [∀ j, MeasurableSpace (X j)]
  {μ : I → ∀ j, Measure (X j)} [∀ w j, IsProbabilityMeasure (μ w j)]
  (e : ∀ w j, Event (μ w j)) (w : I)

/-- The measured projection at infinity from the joint receiver
draw. The only condition before the working box is the fixed ground
embedding. -/
theorem component_arch :
    let _ : IsProbabilityMeasure (sky F none) := instIsProbabilityMeasureRingHomCompletedAtSky _
    MeasurePreserving (fun x => (x.1, x.2.1))
      (component (ProbabilityTheory.cond (sky F none) (extending i u).set) e w)
      (ProbabilityTheory.cond ((Measure.dirac w).prod (sky F none))
        ((extending i u).tagged w).sheets.event) := by
  intro hp
  rw [Event.tagged_cond]
  have := (extending i u).prob
  exact component_complex _ _ _

end
end SectionConjecture.LogBound.ReceiverCost
