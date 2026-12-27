import SectionConjecture.LogBound.PlaneAnchor.Joins

/-!
# The central diagram after a common change of base
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {S J : Hall} {y c r e : Type}
    [DecidableEq y] [Fintype y] [DecidableEq c] [Fintype c]
    [DecidableEq r] [Fintype r] [DecidableEq e] [Fintype e]
    {C₀ : Panel 2 S c} {Y : Panel 2 S y} {R : Panel 2 S r} {A : Panel 2 S e}

/-- All three comparisons use the same changed marks and ground map. -/
def SpanMaps.pull (m : SpanMaps C₀ Y R A) (f : Pass J S) :
    SpanMaps (C₀.pull f) (Y.pull f) (R.pull f) (A.pull f) where
  includeC := m.includeC.pull f
  monoC := m.monoC
  normalize := m.normalize.pull f
  epi := m.epi
  restrictA := m.restrictA.pull f
  monoA := m.monoA

end SectionConjecture.LogBound.PlaneAnchor
