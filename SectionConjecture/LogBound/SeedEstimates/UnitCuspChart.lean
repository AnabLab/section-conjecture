import SectionConjecture.LogBound.SeedEstimates.ChartStart
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ConstantHodge
import OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.PuncturedLines

/-!
# The compact chart for a unit scalar input

For the index-zero case of fxstart 10–16 and trcal 194–212, use
one constant chart on the line with holes zero and one. With cusp
one the reference at displacement one is the auxiliary point two.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport SurfaceMetric PeriodCalibration

/-- The finite family for the grid and the booked unit column can
use the very same chart. The price for the auxiliary vector is one.
The selected grade may have any finite marking. -/
theorem unit_cusp_chart (B : Type) :
    let P := Dummy.markedLines Unit
    let b := Dummy.brass Unit Unit
    let E := Dummy.piece (fun _ : Unit => Dummy.dot Unit)
    P.Punctured ∧ IsCompact (Set.univ : Set Unit) ∧
    (∀ N : ℕ, E.Plays N) ∧
    (∀ x : P.Y, (E.B x).L ≤ (Dummy.dot Unit).L ∧
      FrameBound (E.B x) (E.F x) (b.gen.note () x) 1) ∧
    ∀ (j : B) (v : Smooth Unit), v.B = Dummy.dot Unit → v.F = Dummy.pure Unit →
      ∀ z ∈ P.U (), ChartStart (ι := fun _ : B => Unit) (Tag := fun _ => Unit)
        (T := fun _ => Unit) (P := fun _ => P) (β := fun _ => b)
        (fun _ => E) (fun _ => Set.univ) j v (P.U ()) z := by
  intro P b E
  refine ⟨?_, isCompact_univ, Dummy.plays_dot (I := Unit) Unit, ?_, ?_⟩
  · refine ⟨Bool, inferInstance, inferInstance, fun d _ => if d then 1 else 0,
      fun _ => continuous_const, ?_, ?_⟩
    · intro t u v
      cases u <;> cases v <;> simp
    · intro t z
      change z ≠ 0 ∧ z ≠ 1 ↔ ∀ d : Bool, z ≠ (if d then 1 else 0)
      constructor
      · intro h d
        cases d
        · exact h.1
        · exact h.2
      · exact fun h => ⟨h false, h true⟩
  · intro x
    refine ⟨le_rfl, fun _ => 0, 1, fun _ => 1, Dummy.dot_frame, ?_,
      fun _ h => (h rfl).elim, ?_⟩
    · rw [Matrix.one_mulVec]
      funext i
      change (((Pi.single () 1 : Unit → ℤ) i) : ℂ) = 1
      cases i
      simp
    · intro i
      simp
  · intro j v hB hF z hz
    let x : ↥(Dummy.dom Unit) := ⟨((), z), hz⟩
    exact ⟨(), x, Set.mem_univ _, rfl, rfl, hB, hF⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
end
