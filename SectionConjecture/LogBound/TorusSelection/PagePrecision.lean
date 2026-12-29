import SectionConjecture.LogBound.TorusSelection.PriceCert
import SectionConjecture.LogBound.TorusSelection.BudgetRoom
import SectionConjecture.LogBound.Register.Labels
import SectionConjecture.LogBound.SeedEstimates.SeatLength

/-!
# The stage precision covers the prescribed register

The coefficient of the logarithmic bound is paid for by the actual
reservation. Use the same scale as the assigned page, before the packet.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}

variable {a : StageAt e} {u : RegisterAt a}
variable [Algebra f.π.F ℂ] {z : LocalAt u}
variable {q : WorkingAt z} {v : BudgetAt z}

open SeedEstimates PricePlan OperandLetters

open PriceChange TourFormats.ScalarBills CatalogueLevels.PhysicalLayer

open CircleSeed CircleSeed.OrdinaryTree

/-- A recipe with paired leaves has a block even when every column type is empty. -/
private theorem has_block {Leaf : Type} (r : SourceRecipe Leaf) (n : Leaf → FI) :
    Nonempty (r.shape (fun i => LeafSeat.shape (n i))).J := by
  induction r with
  | leaf _ => exact ⟨.inl ()⟩
  | plus _ _ h _ => exact ⟨.inl h.some⟩
  | cold _ _ _ => exact ⟨.inr ()⟩
  | hot _ _ _ => exact ⟨.inl ()⟩

variable {P : FramePages.{0}} {t : ScalarFormats}
    {cert : PriceCert v (SourceTerms.of_frames z P 6) t}

/-- The common reference is available before any packet. The same estimate
also pays a fixed loss at the two ends of a rebase. -/
theorem PriceInputs.preimage_le_top (ins : PriceInputs q cert) (index : P.Z)
    {i loss : ℕ} (hi : 2 ≤ i) (hl : loss ≤ ins.bottom.val) :
    (u.band.preimage (a.r.round.k i).sqrt).len + loss ≤ ins.top i := by
  have hk : 2 ≤ a.r.round.k i := hi.trans (a.r.round.increasing.id_le i)
  have hk' : (1 : ℝ) ≤ a.r.round.k i := by exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) hk)
  have hs := a.r.round.square hi
  have hp : ((u.band.preimage (a.r.round.k i).sqrt).len : ℝ) ≤
      u.band.width / Real.log 2 * Real.log (a.r.round.k i) := by
    have hw : 2 ≤ (a.r.round.k i).sqrt ^ 2 := hk.trans_eq hs
    have h := SamplePages.length_bound u.band (a.r.round.k i).sqrt hw
    rw [← hs] at h
    rw [MarkedWires.CentralBand.len_preimage]
    exact h
  let : Nonempty (((SourceTerms.of_frames z P 6).formats.recipe index).shape
      ((SourceTerms.of_frames z P 6).formats.shape index)).J := has_block (P.recipe index) (P.n index)
  exact ins.top_length i _ loss ((cert.quote.reservation.seats index).length_le hk'
    (u.band.preimage (a.r.round.k i).sqrt) hp) hl

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
