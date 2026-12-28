import SectionConjecture.LogBound.MarkedCharts.HallFrames
import SectionConjecture.LogBound.MarkedCharts.Transported

/-!
# The chart tower from the prescribed level torsors

For trmark 188–220 retain the same tagged frame as in the transport
comparison. This packages the construction of `LevelTorsors.compatible_frames`
with the actual tag at every level, including the one used on the wire.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.MarkedCharts.HallFrames

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Matrix
open LevelTorsors

local instance : Digit := ⟨2, Nat.prime_two⟩

variable {H : Hall} {I : Type} [DecidableEq I] [Fintype I]
    {X : ArithmeticSystem 2 H I} {h : X.Integral}
    {F : ∀ n : ℕ, Torsor H.A (GL I (ZMod (2 ^ n)))}
    (full : ∀ n, IsFrameTorsor h.onAnchorZ n (F n))

/-- Choose compatible reductions, leaving all the torsors and their
reference frames unchanged. -/
def chosen : ArithmeticSystem.TorsorFrame h where
  T := F
  lower {m n} l :=
    ((full n).tag.map (full m).tag (reduce l) (reduce_level h.onAnchorZ l)).choose
  frame n := (full n).tag.frame
  continuous_frame n := (full n).tag.frame_cont
  compat {m n} l s := (full n).tag.frame_map (full m).tag _
    ((full n).tag.map (full m).tag (reduce l) (reduce_level h.onAnchorZ l)).choose_spec s
  tr_frame n s t p := by
    rw [← h.onAnchorZ_moor]
    exact (full n).tag.frame_transport s t p

theorem chosen_frame (n : ℕ) (s : H.Mark) :
    (chosen full).frame n s = (full n).tag.frame s := rfl

end SectionConjecture.LogBound.MarkedCharts.HallFrames
