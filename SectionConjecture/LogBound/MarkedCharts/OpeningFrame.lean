import SectionConjecture.LogBound.MarkedCharts.TableLevel
import SectionConjecture.LogBound.TraceCharts.RoomMarks
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFrame
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFibers
import OAI.NumberTheory.Transcendence.MumfordTate.J.GlobalCandidates

/-!
# The frame at the opening of a room

For the ordinary vertex in trmark 194–212 and 370–395, choose a full frame
whose reduction reads the prescribed marking after the opening prefix
is removed. The statement and proof sketch are due to worker-2 in #5063.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.TableLevel

open Matrix OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds

local instance openingFrameDigit : Digit := ⟨2, Nat.prime_two⟩

/-- Choose the full frame at the opening of the issued room. The
correction for the opening prefix is on the right. -/
theorem opening_frame {A : Type} [CommRing A] {I : Type} [Fintype I] [DecidableEq I]
    {D : PuncturedLineData A} {S : Bottom} {n : ℕ} {M : MarkedChart S}
    {F : Torsor D.B (GL I (ZMod (2 ^ n)))} (a : TableLevel M D F)
    (r : Room S.c M.F M.e) (s : r.E →+* ℂ) (hs : s r.peg ≠ 0)
    {x : D.B →+* ℂ} (w : Sol x F.A)
    (base : ∀ b, x (a.line (algebraMap S.A S.C.B b)) = s (r.rail (Polynomial.C b)))
    (coord : x (a.line S.C.w) = s (r.rail (Polynomial.C S.c + Polynomial.X ^ M.e.val)))
    (P : GL I ℤ_[2]) :
    ∃ B : GL I ℤ_[2],
      (F.push (ArithmeticSystem.toDigitRing n (B * P⁻¹)) w.toRingHom).comp a.read.toRingHom =
        TraceCharts.RoomMarks.mark r s hs := by
  have hline (b : S.C.B) :
      (w.toRingHom.comp a.read.toRingHom) (algebraMap S.C.B M.F.A b) = x (a.line b) :=
    (congrArg w.toRingHom (RingHom.congr_fun a.on_line b)).trans (w.commutes _)
  have := CompositeHeights.countable_cage S.C
  obtain ⟨g, hg⟩ := (M.F.unique_push (w.toRingHom.comp a.read.toRingHom)
    (TraceCharts.RoomMarks.mark r s hs) (S.C.hom_ext
      (fun b => (hline _).trans ((base b).trans (TraceCharts.RoomMarks.mark_base r s hs b).symm))
      ((hline _).trans (coord.trans (TraceCharts.RoomMarks.mark_line r s hs).symm)))).exists
  obtain ⟨U, hU⟩ := OAI.NumberTheory.Transcendence.MumfordTate.J.Global.Graph.surj_redGL
    (n := I) ⟨2, Nat.prime_two⟩ n (a.deck.symm g)
  have lift : ArithmeticSystem.toDigitRing n U = a.deck.symm g := hU
  refine ⟨U * P, ?_⟩
  rw [mul_inv_cancel_right, lift, ← a.push, a.deck.apply_symm_apply, hg]

end SectionConjecture.LogBound.MarkedCharts.TableLevel
