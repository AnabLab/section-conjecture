import SectionConjecture.LogBound.SeedEstimates.ExcursionOrder

/-!
# The two cusp occurrences of a whole seed tour

Trmark 163–217, 309–315. Use the same projection from the product of
frames at both ends. An interior return to the displaced reference
point still uses the ordinary sheet there.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ExcursionOrder

variable {I J : Type} {d : I → ℕ} {n : ℕ} (o : ExcursionOrder d n)

/-- Read an existing product factor at every step. Only the two
outer ends move from the reference point to the cusp. -/
def routeIndex (cusp : J) (inside : StopIndex d → J) (j : Fin (n + 1)) : J :=
  if j = 0 ∨ j = Fin.last n then cusp else inside (o.atStep j)

theorem routeIndex_closed (cusp : J) (inside : StopIndex d → J) :
    o.routeIndex cusp inside (Fin.last n) = o.routeIndex cusp inside 0 := by
  simp [routeIndex]

theorem routeIndex_interior (cusp : J) (inside : StopIndex d → J)
    {j : Fin (n + 1)} (start : j ≠ 0) (finish : j ≠ Fin.last n) :
    o.routeIndex cusp inside j = inside (o.atStep j) := by
  simp [routeIndex, start, finish]

theorem routeIndex_tip (cusp : J) (inside : StopIndex d → J)
    (i : I) (h : (o.pos i).succ ≠ Fin.last n) :
    o.routeIndex cusp inside (o.pos i).succ = inside (stopIndex d i (Fin.last (d i))) := by
  rw [o.routeIndex_interior cusp inside (Fin.succ_ne_zero _) h, o.tip]

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ExcursionOrder
