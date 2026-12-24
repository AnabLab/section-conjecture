import SectionConjecture.LogBound.TapPrices.Units
import SectionConjecture.LogBound.TapTemplates.Ports
import SectionConjecture.LogBound.TapTemplates.Pairs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.LatticeTracks

/-!
# The underlying valued lattice of a track

Sections 15–16. The scalar attached to each tile is removed
at its actual finite value. We identify the normalized track by
zero volume, without requiring that its sequence of marks converge.
-/

namespace SectionConjecture.LogBound.TapPrices

noncomputable section
open Matrix
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry Schanuel.ShiftedLattice
open OAI.Analysis Filter
open scoped Classical ValuedScan
open ValuedCenter

open PeriodBounds Schanuel.Circuit FlagTests TapTemplates
open scoped Topology

variable [OperatorBounds] [HasFullValueGroup] {ι : Type} {b : ChargeScale ι}
    {k : DenseValueField} (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i))
    {X : Safe (b.frost k)}

local notation "C₀" => PriceSystem.frost b k s p
local notation "W₀" => b.envₚ s p

/-- Remove the price marks while keeping all ports and sites. -/
def bare (q : Track X) : ValuedPresentation W₀ X.bulk X :=
  ValuedPresentation.ofGen (W := W₀) (d := X.bulk) X.toFrame (fun i => (q.tile i).gen)
    (cap_dim b.U X.toReg).mild q.rad_eps.mild

omit [OperatorBounds] in
/-- The tests concern the probe matrices before payment. -/
theorem tests {R : ∀ i, Tests (X i)} {q : Track X}
    (h : ∀ i, Reads (q.tile i).gen (R i)) : TapTemplates.Represents (bare s p q) R :=
  fun i => ⟨_, rfl, h i⟩

/-- Paying the marked price is the same as translating the
unpaid lattice by its indexwise log norm. -/
theorem paid (q : Track X) :
    q.lat C₀ = move (bare s p q).lat (fun i => (W₀).t i * Real.log (ν (q.mark i))) := by
  have hn (i) : q.mark i ≠ 0 := (b.frost k).fire.blot_ne _
  rw [← cash _ _ hn, ← ValuedPresentation.push_lat]
  change (q.briq.scroll.frost s p).lat = _
  apply congrArg ValuedPresentation.lat
  apply ValuedPresentation.ext
  intro i
  change (q.briq.gen i).pp = (q.tile i).gen.pp.push _ (.csmul_one (hn i))
  rw [← GHZ.pp_push]
  refine congrArg Gen.pp (GHZ.gen_ext rfl (heq_of_eq ?_))
  change q.mark i • (q.tile i).gen.mat = (q.mark i • 1) * _
  rw [smul_mul, Matrix.one_mul]

/-- Every zero-volume realization of these tests has the
specified canonical representative as its value. -/
theorem value {R : ∀ i, Tests (X i)} {x : Hall C₀ X}
    {r : ValuedPresentation W₀ X.bulk X} (hx : Shows x R) (hr : TapTemplates.Represents r R) :
    x.val = center r.lat := by
  obtain ⟨hv,q,hq,t⟩ := hx
  have hz : vol x.val = 0 := by
    rw [← Zone.liftH_vol, hv]
    simp
  rw [hq, paid, (tests s p t).same hr] at hz ⊢
  exact eq_center _ hz

end
end SectionConjecture.LogBound.TapPrices
