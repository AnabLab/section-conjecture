import SectionConjecture.LogBound.TorusLevels.CentralTicket

/-!
# The H reading on the seats of the issued arc

Trmark 298–332, trchoice 371–425. A mark names both an ordered ticket of
the belt and a seat of the original full fibre. The passage to the measured
chart changes neither this ordinal nor the prescribed central sample.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusLevels.PreparedPlan.DirectCommon

open OAI.NumberTheory.Transcendence PeriodBounds MarkedCharts
open HodgeBounds.FourierGates SeedEstimates.ArchSlice

universe u

variable {Sd : Type} {hall : Sd → MarkedSystems.Hall} {k J α : ℝ} {M N : ℕ}

/-- The reading and the marked seats on a single registered order.
The seats may repeat. They are fixed before choosing a pair. -/
structure ArcOrder (frames : ∀ s, SeedFrames (hall s)) (levels : Sd → ℕ)
    (k J α : ℝ) (M : ℕ) (Ω : Type u) where
  issued : ReadingOrder k J α M
  belt : HOrder frames levels issued
  seat : Fin M → Ω

namespace ArcOrder

variable {frames : ∀ s, SeedFrames (hall s)} {levels : Sd → ℕ} {Ω : Type u}
    (a : ArcOrder frames levels k J α M Ω)

/-- The day uses the same ordered entries and route, with the measured
phase at every wire coordinate, including the two private axes. -/
def Reads (day : ReadingOrder k J α N) (seats : Fin N → Ω) {ℓ : PrescribedBranch ℂ}
    (read : ∀ l, ReadAt (day.2.1 l) ℓ day.2.2.S) : Prop :=
  ∃ h : N = M, day = a.issued.atCount h ∧
    (∀ l, seats l = a.seat (Fin.cast h l)) ∧
    ∀ l j z, (read l).phase j z = (read l).ψ ((day.2.1 l).chart.wire j z)

variable {a}
set_option maxHeartbeats 400000 in
/-- Both programs on the measured chart at the prescribed seat come from
the ticket of the same ordinal on the issued list. -/
theorem Reads.at_slot {day : ReadingOrder k J α N} {seats : Fin N → Ω}
    {ℓ : PrescribedBranch ℂ} {read : ∀ l, ReadAt (day.2.1 l) ℓ day.2.2.S}
    (r : a.Reads day seats read) (l : Fin N) :
    ∃ i : Fin M, i.val = l.val ∧ seats l = a.seat i ∧
      (day.2.1 l).data =
        entryPrograms (a.belt.row i).moving ((a.belt.row i).scalar a.belt.source.scalar) ∧
      ∃ ρ : ReadAt (a.issued.2.1 i) ℓ a.issued.2.2.S, HEq ρ (read l) ∧
        (∀ j z, ρ.phase j z = ρ.ψ ((a.issued.2.1 i).chart.wire j z)) ∧
        ∀ τ, (a.belt.ticket i).measured ρ τ = (read l).programs τ ∧
          HEq (read l).chart ρ.chart := by
  obtain ⟨h, same, seat, phases⟩ := r
  exact ⟨Fin.cast h l, rfl, seat l, a.belt.at_mark same l (read l) (phases l)⟩

end ArcOrder
end SectionConjecture.LogBound.TorusLevels.PreparedPlan.DirectCommon
end
