import SectionConjecture.LogBound.GridProfiles.Induction
import SectionConjecture.LogBound.GridInputs.Assembly

/-!
# Resolution for the binary thermal system

[A, Corollary G.11] and §23.8. Use the rank-two estimate and
the two orientations on the given marked square.
-/

namespace SectionConjecture.LogBound.GridProfiles

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric Vec

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds
local instance : Vec.Meter := Vec.Meter.holds
local instance : Digit := ⟨2, Nat.prime_two⟩

/-- Only the signs for the given binary thermal sequence are
needed. The representatives of the grid are arbitrary. -/
def Orientations : Prop :=
  ∀ (Z : ThermalSequence ℕ) (t : Therm), 0 < t.width → 0 < t.l → t.u < 1 →
    Grid.Signs Vec.gauge Z.B Z.K t

/-- Given the thermal orientations, finite resolution holds on
every marked grid without a further choice of representatives. -/
theorem resolve (signs : Orientations) : GridInputs.Resolution := by
  intro Z a _ rk t hw hl hu center N s W mark g
  have h := bases Z.trace rk g center mark
  exact ⟨h.zero, h.two, fun _ _ _ hb lo hi =>
    whole Z.trace g (signs Z t hw hl hu) h hb lo hi⟩

end
end SectionConjecture.LogBound.GridProfiles
