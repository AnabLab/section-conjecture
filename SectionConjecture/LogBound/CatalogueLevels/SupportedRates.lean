import SectionConjecture.LogBound.CatalogueLevels.CuspRates
import SectionConjecture.LogBound.CatalogueLevels.JointLayer

/-!
# The physical layer with its prescribed speeds and supported prices

Fxgrid 31–47 and trchoice 371–425. Keep the common rank and speed
choice made before the wire limits. The sample of the physical layer
and its companion have the same cloud and retained days.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CatalogueLevels

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open CalibratedSides ThermalSamples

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

local instance jointAtRatesLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance jointAtRatesDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance jointAtRatesArena : Arena.Facts := Arena.Facts.holds

open ChosenModes

variable {N rank : ℕ}

/-- The prescribed cusp rates and every supported realization belong
to one and the same series on the given outer filter. -/
theorem joint_at_rates (v : GridInputs.CuspRates N rank)
    {q : Pair p R} (tested : Tested a q)
    (hs : (design ha hc z).plan.Selected sel) (l₀ : ℕ)
    (L : Ultrafilter ℕ) (hL : L.toFilter ≤ atTop) :
    ∃ y : PhysicalLayer u N l₀, y.L = L ∧ y.rates = v.rates ∧
      Nonempty (∀ j, Companion R (y.V j)) := by
  obtain ⟨V, prices⟩ := ThermalSamples.series_joint u tested hs
  obtain ⟨g⟩ := v.layer (input u V hL)
  obtain ⟨b⟩ := g.frame.supply l₀
  exact ⟨⟨L, hL, V, v.rates, g, b⟩, rfl, rfl, prices⟩

end
end SectionConjecture.LogBound.CatalogueLevels
