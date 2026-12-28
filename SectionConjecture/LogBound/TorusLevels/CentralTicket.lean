import SectionConjecture.LogBound.TorusLevels.IssuedEntries
import SectionConjecture.LogBound.SeedEstimates.FixedSource
import SectionConjecture.LogBound.SeedEstimates.ReadingOrder

/-!
# One central instruction at the registered H seats

The initial changes of the ticket table have trivial reductions. Thus the
entire central sample of each registered occurrence is the sample of the
issued belt. The observed rows remain the ones of its own ticket.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusLevels.PreparedPlan.DirectCommon.OccurrenceTicket

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open SeedEstimates
open SeedEstimates.ArchSlice HodgeState Matrix RootedSweep PriceChange
open SeedEstimates.ArchSlice.Wire.Letters
open scoped Grid Alphabet

attribute [local instance] issuedEntriesLaws issuedEntriesDigit issuedEntriesArena

variable {Sd : Type} {hall : Sd → MarkedSystems.Hall} {frames : ∀ s, SeedFrames (hall s)}
    {levels : Sd → ℕ} {F : OccurrenceFormat} {k J α : ℝ} {x : F.Entry k J α}
    (r : OccurrenceTicket frames levels x)

/-- Auxiliary samples for all occupied bins, taken on the registered wires. -/
abbrev Tips :=
  letI := r.decEq
  letI := r.fintype
  ∀ b g h, Wire.ReservedPick (LetterTable.write (r.table.wire b g h) (r.table.point b g h).rows)

/-- The start and the auxiliary tips refer to the table on the registered chart. -/
def Normalized (d : r.Tips) : Prop :=
  letI := r.decEq
  letI := r.fintype
  r.table.FixedPattern d

/-- Accepted input to the belt registration. The dependent pair retains
the prescribed auxiliary walks on precisely the table of the occurrence. -/
abbrev Fixed (frames : ∀ s, SeedFrames (hall s)) (levels : Sd → ℕ) (x : F.Entry k J α) :=
  Σ q : OccurrenceTicket frames levels x, { d : q.Tips // q.Normalized d }

set_option maxHeartbeats 400000 in
/-- Register the actual H occurrence without changing its sample a second
time. At the occupied bins the terminal representative reduces to one,
and at unused bins the readout uses the identity. -/
def of_table (x : F.Entry k J α)
    [dec : ∀ b, DecidableEq (x.data.ι b)] [fin : ∀ b, Fintype (x.data.ι b)]
    {N bound : ℕ} {cover : ∀ b, FrameCover (x.data.ι b) N bound}
    (t : TicketTable cover x.data.moving.p x.data.moving.ℓ x.data.moving.σ)
    (line : x.data.B → Sd) (onLedger : t.Over frames levels line)
    (written : x.data.moving.r = t.rows) (chart : t.OnChart written x.chart)
    (d : ∀ b g h, Wire.ReservedPick (LetterTable.write (t.wire b g h) (t.point b g h).rows))
    (fixed : t.FixedPattern d) :
    Fixed frames levels x :=
  ⟨{ decEq := dec
     fintype := fin
     N := N
     bound := bound
     cover := cover
     table := t
     line := line
     onLedger := onLedger
     written := written
     onChart := chart
     centre := x.data.moving.m
     input := (x.data.moving.source_trivial t.representative fun b g h =>
       by rw [t.reduce_representative, TicketTable.matrix, Wire.Ticket.matrix,
         fixed.start b g h, map_one]).symm },
    d, fixed⟩

variable {d : r.Tips}

set_option maxHeartbeats 400000 in
/-- On a belt, the right side is definitionally the same sample at every mark.
In particular both the source feed and the pattern of the central page are fixed. -/
theorem centre_eq (fixed : r.Normalized d) : r.centre = x.data.moving.m := by
  let _ := r.decEq
  let _ := r.fintype
  have hd : r.table.FixedPattern d := fixed
  let v : Moving x.data.ι k J α := { x.data.moving with m := r.centre }
  have keep := v.source_trivial r.table.representative fun b g h => by
    rw [r.table.reduce_representative, TicketTable.matrix, Wire.Ticket.matrix,
      hd.start b g h, map_one]
  exact keep.symm.trans r.input.symm

variable {ℓ' : PrescribedBranch ℂ} {S : F.Y → ℝ} (ρ : ReadAt x ℓ' S) (σ' : qbar →+* ℂ)

/-- Read the program directly on the table, preserving the central sample. -/
def measured : EntryPrograms k J α :=
  letI := r.decEq
  letI := r.fintype
  let obs := r.onChart.observed ℓ' σ' ρ.hd S ρ.ψ ρ.W ρ.hW ρ.hS
  let read := x.data.moving.reread ℓ' σ' ρ.hd ρ.W ρ.hW ρ.phase
  let v : Moving x.data.ι k J α := { read.moving with m := r.centre, r := obs.rows }
  entryPrograms v (read.scalar x.data.scalar)

set_option maxHeartbeats 400000 in
/-- Read the observed wires in the original central coordinates. Both program
components use the branch and embedding of the same occurrence. -/
theorem original_programs (fixed : r.Normalized d)
    (phases : ∀ j z, ρ.phase j z = ρ.ψ (x.chart.wire j z)) :
    r.measured ρ σ' = ρ.programs σ' := by
  let _ := r.decEq
  let _ := r.fintype
  let read := x.data.moving.reread ℓ' σ' ρ.hd ρ.W ρ.hW ρ.phase
  let obs := r.onChart.observed ℓ' σ' ρ.hd S ρ.ψ ρ.W ρ.hW ρ.hS
  have rows : read.moving.r = obs.rows :=
    r.onChart.chart_rows ℓ' σ' ρ.hd S ρ.ψ ρ.W ρ.hW ρ.phase ρ.hS phases
  have feed : read.moving.m = r.centre := (r.centre_eq fixed).symm
  exact congrArg₂ (fun m R => entryPrograms
    ({ read.moving with m := m, r := R } : Moving x.data.ι k J α)
    (read.scalar x.data.scalar)) feed.symm rows.symm

end SectionConjecture.LogBound.TorusLevels.PreparedPlan.DirectCommon.OccurrenceTicket

namespace SectionConjecture.LogBound.TorusLevels.PreparedPlan.DirectCommon

open OAI.NumberTheory.Transcendence PeriodBounds MarkedCharts
open HodgeBounds.FourierGates SeedEstimates.ArchSlice

variable {Sd : Type} {hall : Sd → MarkedSystems.Hall} {k J α : ℝ} {M N : ℕ}

/-- Trmark 298–332. A fixed pair of source programs generates the rows
at every mark of the order. The normalization uses the actual registered
table and the prescribed auxiliary walks at that mark. -/
structure HOrder (frames : ∀ s, SeedFrames (hall s)) (levels : Sd → ℕ)
    (issued : ReadingOrder k J α M) where
  source : EntryPrograms k J α
  row : Fin M → HRead source.moving
  programs : ∀ l, (issued.2.1 l).data =
    entryPrograms (row l).moving ((row l).scalar source.scalar)
  ticket : ∀ l, OccurrenceTicket frames levels (issued.2.1 l)
  tips : ∀ l, (ticket l).Tips
  fixed : ∀ l, (ticket l).Normalized (tips l)

namespace HOrder

variable {frames : ∀ s, SeedFrames (hall s)} {levels : Sd → ℕ}
    {issued : ReadingOrder k J α M} (r : HOrder frames levels issued)

set_option maxHeartbeats 400000 in
/-- Keep the measured chart and both program equations at the issued
ordinal. The number of marks only changes the type of the ordinal. -/
theorem at_mark {day : ReadingOrder k J α N} {h : N = M}
    (same : day = issued.atCount h) (l : Fin N)
    {ℓ : PrescribedBranch ℂ} (ρ : ReadAt (day.2.1 l) ℓ day.2.2.S)
    (phases : ∀ j z, ρ.phase j z = ρ.ψ ((day.2.1 l).chart.wire j z)) :
    let i := Fin.cast h l
    let x := issued.2.1 i
    (day.2.1 l).data = entryPrograms (r.row i).moving ((r.row i).scalar r.source.scalar) ∧
      ∃ σ : ReadAt x ℓ issued.2.2.S, HEq σ ρ ∧
        (∀ j z, σ.phase j z = σ.ψ (x.chart.wire j z)) ∧
        ∀ τ, (r.ticket i).measured σ τ = ρ.programs τ ∧ HEq ρ.chart σ.chart := by
  obtain ⟨hx, σ, he, hσ, hread⟩ := ReadingOrder.at_mark same l ρ phases
  refine ⟨hx.trans (r.programs _), σ, he, hσ, fun τ => ?_⟩
  exact ⟨((r.ticket _).original_programs σ τ (r.fixed _) hσ).trans (hread τ).1.symm,
    (hread τ).2⟩

end HOrder
end SectionConjecture.LogBound.TorusLevels.PreparedPlan.DirectCommon
