import SectionConjecture.LogBound.SignalReadings.Metric

/-!
# One signal scale for all five distances

Sections 20.1 and 21.7. The cold anchor, each reference, the
point at H, both common calculations and the terminal action
keep their indices. No independent renormalization of any
entry of (17.3) is made.
-/

namespace SectionConjecture.LogBound.SignalReadings

noncomputable section
open Flags
open scoped Classical

variable {R : ℝ} (h : 0 < R)

/-- Normalize the entire array on the arc at once. -/
def sample (s : Sample) : Sample where
  p := s.p
  n := s.n
  pos := s.pos
  X := Normal h s.X
  atlas i := atlas h (s.atlas i)
  z i := ⟨s.z i⟩

/-- Keep the marked points and the one permutation on the four pairs. -/
def transport (g : Flags.Transport) : Flags.Transport where
  arc := sample h g.arc
  e := g.e
  Y := Normal h g.Y
  point k := ⟨g.point k⟩
  ref a k := ⟨g.ref a k⟩
  shared k x := ⟨g.shared k x.val⟩
  iso k := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    exact congrArg (· / R) ((g.iso k).dist_eq x.val y.val)
  carries a ha k := congrArg Normal.mk (g.carries a ha k)
  D k x := ⟨g.D k x.val⟩
  strip a ha k x := congrArg (· / R) (g.strip a ha k x.val)
  compose k := congrArg Normal.mk (g.compose k)

/-- The five normalized values are exactly the raw distances over R. -/
theorem actual (g : Flags.Transport) (a : Test) (k : Fin g.arc.n) :
    (transport h g).actual a k = g.actual a k / R := by
  unfold Flags.Transport.actual
  split_ifs <;> rfl

/-- The squared anchor distance uses the square of the same divisor. -/
theorem anchor (g : Flags.Transport) (a : Test) (k : Fin g.arc.n) :
    dist ((transport h g).arc.atlas k).cold ((transport h g).arc.reference a k) ^ 2 =
      dist (g.arc.atlas k).cold (g.arc.reference a k) ^ 2 / R ^ 2 :=
  div_pow _ _ _

/-- Equation for the raw signal divisor used in both catalogues.
The cap width in §20 is one half. -/
theorem cap (x : ℝ) : x / (R / 2 / Real.sqrt 2) = Real.sqrt 2 * x / (1 / 2 * R) := by
  simp only [div_div_eq_mul_div]
  ring

end
end SectionConjecture.LogBound.SignalReadings
