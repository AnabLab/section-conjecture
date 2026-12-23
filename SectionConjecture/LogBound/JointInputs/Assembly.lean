import SectionConjecture.LogBound.JointInputs.Schedule

/-!
# Simultaneous input to the survey

Sections 12–14, 17–23 and Theorem 19.1 (`thm:pair5`).
A choice of arithmetic lists and the geometric tests on their
own marked points suffices. One binary index increment works
for all levels of the lists.
-/

namespace SectionConjecture.LogBound.JointInputs

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open JointPlan

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {l : o.Charts f.π.toProjector}

variable {F : Realization.Bands} {ε δ : ℝ} {d R₀ t₀ : ℕ}

/-- Pick a single multiple and its ring, a fixed field, radius
and binary increment as in Proposition 12.1, and specify the
lists, cloud prices and tests at the resulting points. -/
def Inputs (l : o.Charts f.π.toProjector) (hr : r.Affine)
    (F : Realization.Bands) (ε : ℝ) (d R₀ t₀ : ℕ) (δ : ℝ) : Prop :=
  ∃ (_ : NumberField f.π.F) (_ : Algebra f.π.F ℂ),
  ∃ (s : l.Multiple) (D : s.Ring c) (B : Disk l.T ℂ_[p])
    (E : IntermediateField f.π.F ℂ_[p]) (t : ℕ) (R : Roof qbar Set.univ),
  ∃ (a : RowAssembly.Lists r E D B t d R) (place : Reverse.Place p)
    (hc : a.Costs place) (z : Construction.Regime),
      Before hr hc z F ε R₀ t₀ δ

/-- Use the marked samples themselves, prior to any geometric
selection. The receiver and its price estimates, including the
exceptional sets, are fixed for all schedules. -/
theorem Inputs.design {hr : r.Affine} (h : Inputs l hr F ε d R₀ t₀ δ)
    (supply : GridInputs.Supply) :
    ∃ v : JointPlan.Design p r.window.toBand r.round (2 * f.π.a),
      v.Scheduled F ε d R₀ t₀ δ := by
  obtain ⟨_, _, s, D, B, E, t, R, a, place, hc, z, hs⟩ := h
  exact ⟨RowAssembly.Lists.design hr hc z, hs.schedule supply⟩

end
end SectionConjecture.LogBound.JointInputs
