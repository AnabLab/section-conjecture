import SectionConjecture.LogBound.ThermalSamples.Pass
import SectionConjecture.LogBound.RowAssembly.Retain

/-!
# The actual thermal choices on the retained schedule

Section 23.8. Use the two original selections of the cloud
index and the exact square of the retained label.
-/

namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open HodgeBounds.DiagramBounds

/-- Install all template tests before the experiment. This
is a condition on levels, without a choice of the schedule. -/
def Tested (a : RowAssembly.Lists r E D B t d R) (q : Pair p R) : Prop :=
  ∀ i n hi, Equipped (a.level i n hi) q

/-- The joint thermal data along the selected experiment.
This remembers the original prices, even on days for which
the template test was not requested. -/
abbrev Series :=
  ∀ j, Sample ((((Register.schedule u r.round).scale j) ^ 2 : ℕ) : ℝ)
    (result u j).cloud (thin u j ∘ (result u j).index)
    (oil (retained u j) (thin u j) (result u j))

variable {q : Pair p R}

/-- The marked readings already imply existence at all
retained scales. The scale equality uses the actual list index. -/
theorem series (h : Tested a q)
    (hs : (RowAssembly.Lists.design ha hc z).plan.Selected sel) :
    Nonempty (Series u) := by
  have he (j : ℕ) : Equipped (retained u j) q := h _ _ _
  have hp (j : ℕ) := setup (retained u j) (thin u j) (result u j) q
    (he j) (hs _ _ (u.valid (j + 2))).1
  have hc (j : ℕ) : Nonempty (Sample ((((Register.schedule u r.round).scale j) ^ 2 : ℕ) : ℝ)
      (result u j).cloud (thin u j ∘ (result u j).index)
      (oil (retained u j) (thin u j) (result u j))) := by
    rw [← RowAssembly.Lists.scale u j]
    exact hp j
  exact ⟨fun j => (hc j).some⟩

end
end SectionConjecture.LogBound.ThermalSamples
