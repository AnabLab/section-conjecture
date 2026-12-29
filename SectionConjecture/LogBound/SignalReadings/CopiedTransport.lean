import SectionConjecture.LogBound.SignalReadings.Places
import SectionConjecture.LogBound.ValuedWindow.CopiedRows

/-!
# The receiver transport at a common table length

Sections 21.7 and 23.8. Repeat the complete receiver diagrams.
Transport the single permutation for the four common tests
while leaving the copy index fixed. The arc is still read in
its original order and every cold reference is copied with it.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Flags Volume OperandTests SignalReadings

variable {N : ℕ}

/-- Copy whole marked windows of the same atlas, with their points. -/
def Flags.Sample.pad (v : Sample) (e : WindowCopies N v.n) : Sample where
  p := v.p
  n := N
  pos := e.pos
  X := v.X
  atlas i := v.atlas (e.index i)
  z i := v.z (e.index i)

/-- Use the same permutation on each copy. Both final transports
are those at the corresponding physical window. -/
def Flags.Transport.pad (g : Transport) (e : WindowCopies N g.arc.n) : Transport where
  arc := g.arc.pad e
  e := e.lift g.e
  Y := g.Y
  point i := g.point (e.index i)
  ref j i := g.ref j (e.index i)
  shared i := g.shared (e.index i)
  iso i := g.iso (e.index i)
  D i := g.D (e.index i)
  carries j hj i := by
    change Fin N at i
    change g.shared (e.index i) (g.ref j (e.index i)) =
      g.arc.reference j (e.index (e.lift g.e i))
    rw [e.index_lift, g.carries j hj]
  strip j hj i x := by
    change g.arc.X at x
    change Fin N at i
    change dist (g.D (e.index i) x) (g.arc.reference j (e.index (e.lift g.e i))) =
      dist x (g.arc.reference j (e.index (e.lift g.e i)))
    rw [e.index_lift, g.strip j hj]
  compose i := by
    change Fin N at i
    change g.D (e.index i) (g.shared (e.index i) (g.point (e.index i))) =
      g.arc.z (e.index (e.lift g.e i))
    rw [e.index_lift, g.compose]

variable {g : Transport} (e : WindowCopies N g.arc.n) {a : Test}
  {Q : Operands.{1} g.arc.n} {p : Points Q}

/-- The coordinate identifications are the original ones on the
arc for H, and on the common register for the four other tests. -/
theorem SignalReadings.Displays.pad (h : Displays g a p) :
    Displays (g.pad e) a (e.points p) := by
  unfold Displays at h ⊢
  split_ifs at h ⊢ <;> exact fun i => h (e.index i)

end
end SectionConjecture.LogBound
