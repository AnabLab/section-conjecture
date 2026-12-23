import SectionConjecture.LogBound.GridInputs.Assembly

/-!
# Choosing field tests on the same grid

Section 23.8 and erratum A-1. The width and the rank bound
precede activation. The field estimates, radii and test lists
precede the choice of amplitudes.
-/

namespace SectionConjecture.LogBound.JointInputs

noncomputable section

open Filter Topology Flags Construction JointPlan Realization
open OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open RetainedTests ScheduleFields Frame Frame.Budget

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds
local instance : Digit := ⟨2, Nat.prime_two⟩

variable {w : Survey} {r : w.Schedule} {N d : ℕ}

/-- The available thermal inputs, with one choice of rates
before the input sequence. -/
structure RegionData (r : w.Schedule) (N d : ℕ) where
  q : GridInputs.Input r
  rates : Grid.Rates
  g : GridInputs.Layer q N rates
  budget : g.frame.Budget d
  a : ℝ
  area : 0 ≤ a
  c : ℝ
  h : budget.Radii c
  tests : budget.ListAt a c

namespace RegionData

variable (p : RegionData r N d)

/-- This whole family uses the ultrafilter of the thermal grid. -/
def fields : Realization.Fields r :=
  p.h.fields p.area p.tests

/-- One finite list of realized transport tests per index. -/
abbrev Trials := Net p.h p.a

/-- The degree, field size and geometric separation are paid at
the actual squared arithmetic scale. -/
theorem scale (i : ℕ) : p.q.Z.K.height i = ((r.scale i ^ 2 : ℕ) : ℝ) := p.q.height i

/-- Availability for every activated grid, with location choices
allowed to depend on the requested field and depth estimates. -/
def Works (P : RegionData r N d → Prop) : Prop :=
  ∀ v : Grid.Rates, ∃ q : GridInputs.Input r,
    ∀ g : GridInputs.Layer q N v, ∀ b : g.frame.Budget d,
      ∃ (a : ℝ) (ha : 0 ≤ a) (c u w : ℝ),
        ∀ h : b.Radii c, u ≤ h.C → w ≤ h.D →
          ∃ L : b.ListAt a c, P ⟨q, v, g, b, a, ha, c, h, L⟩

/-- It suffices to choose the actual locations after the field and
depth estimates, at any larger requested thresholds. The conclusion
retains the original input, grid, budget and radii together. -/
theorem assemble (supply : GridInputs.Supply) (hn : 1 ≤ N)
    {P : RegionData r N d → Prop}
    (make : Works P) :
    ∃ p : RegionData r N d, P p := by
  obtain ⟨v, hv⟩ := GridInputs.layers supply hn
  obtain ⟨q, hq⟩ := make v
  obtain ⟨g⟩ := hv q
  obtain ⟨b⟩ := g.frame.supply d
  obtain ⟨a, ha, c, u, w, hh⟩ := hq g b
  obtain ⟨h, hc, hd⟩ := b.radii c u w
  obtain ⟨L, hl⟩ := hh h hc hd
  exact ⟨_, hl⟩

end RegionData

end
end SectionConjecture.LogBound.JointInputs
