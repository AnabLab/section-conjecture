import SectionConjecture.LogBound.ScheduleFields.Locations

/-!
# One finite list of location data before choosing the amplitude

Appendix A, Proposition A.1 (`prop:ucal`), §23.8
and erratum A-1, steps 1–2. The list is fixed before
the dyadic mode is chosen. Its entries retain the
degree, unreduced fee and both endpoint labels.
-/

namespace SectionConjecture.LogBound.ScheduleFields

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds Vec SurfaceMetric LimitStates Schanuel.MovingFlags
open Filter Topology
open scoped UpperHalfPlane
open Flags RetainedTests Variation

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable [Digit] {w : Survey} {r : w.Schedule} {N d : ℕ}

namespace Frame.Budget

variable {F : Frame r N} (b : F.Budget d) {a c D : ℝ}

/-- The finite list at each index may have arbitrary size
and depend on the full experiment. The scalar conditions are
part of the input at every fixed precision. -/
structure ListAt (b : F.Budget d) (a c : ℝ) where
  Γ : ℕ → Type
  [finite : ∀ i, Finite (Γ i)]
  loc : ∀ i, Γ i → Location F d a c i
  values : ∀ i j, Hole.Values (b.edge (loc i j))
  ok : ℕ → ℕ → Prop
  fixed : ∀ n, ∀ᶠ i in F.Z.U, ok i n

attribute [local instance] ListAt.finite

/-- The family uses the given list itself. No item is
selected, duplicated or discarded. -/
def family (ha : 0 ≤ a) (hD : Hole.Adequate (max c b.C) D) (L : b.ListAt a c) :
    Hole.Family r where
  L := F.Z.U
  large := F.free
  k i := r.scale i ^ 2
  square _ := rfl
  a := a
  area_nonneg := ha
  C := max c b.C
  D := D
  depth := hD
  E := b.rate
  small := b.small
  nonneg := .of_forall fun i => div_nonneg (b.nonneg i) (F.unit_pos i).le
  Γ := L.Γ
  edge i j := b.edge (L.loc i j)
  values := L.values
  bounds := .of_forall fun i j => b.bounds (L.loc i j)
  ok := L.ok
  fixed := L.fixed

end Frame.Budget

end
end SectionConjecture.LogBound.ScheduleFields
