import SectionConjecture.LogBound.ActivationPlane.Copies
import SectionConjecture.LogBound.ActivationPlane.Double

/-!
# The join of the two activations

[A, §F.8, (F4)], used for the Hodge grid in Appendix A
and §23.8. Move both tests onto the same join representative
and test the two real coordinates with that representative.
-/

namespace SectionConjecture.LogBound.ActivationPlane

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates Schanuel.MovingFlags
open Schanuel.Circuit Schanuel.CAT
open Filter Topology Arena
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
variable {t : Therm}
variable {m : ∀ i, Meter (B.arena i)}

open FullBand
variable {u z w : ComplexBand B t Unit}
variable {a : Activation B}

/-- The valuation and the two lower edges give a sharp upper
bound for the length gain on the join. -/
theorem join_le (hx : Activation.Edge u z) (hy : Activation.Edge u w) :
    (z ⊔ w).length - u.length ≤ algebraMap ℝ _ (2 * t.width) := by
  calc
    _ = z.length + w.length - (z ⊓ w).length - u.length := by
      rw [← FullBand.valuation]; abel
    _ ≤ z.length + w.length - u.length - u.length := by
      exact sub_le_sub (sub_le_sub le_rfl (length_mono (le_inf hx.le hy.le))) le_rfl
    _ = (z.length - u.length) + (w.length - u.length) := by abel
    _ = _ := by rw [hx.length, hy.length, two_mul, map_add]

/-- The join passes the two coordinate tests, by upward
transport of the positive and negative queries, followed
by taking the two linear combinations. -/
theorem simultaneous (hK : B.Trace K) (hm : AsymptoticMeasurements B.U K.height m)
    (hs : a.PhaseSeeds K m) (hw : 0 < t.width) :
    ∀ j, Reads K m (a.P t ⊔ a.N t).rep (coordQ j) := by
  have h := (a.P t ⊔ a.N t).shows
  obtain ⟨hp, op⟩ := SeedGrid.plus hm hs hw
  have pn : Reads K m (a.minus t) minusQ := by
    obtain ⟨v, hv, e⟩ := hs.plus t hw
    unfold Activation.minus
    rw [e]
    exact reads ((Glow.holds.applies hm t).complex hv).2.2.2
  have hn : (a.minus t).Shows (a.N t) := hp.shows.conj.live.shows
  have p := transfer hK hm h hp.shows le_sup_left (reads op.pass)
  have n := transfer hK hm h hn le_sup_right pn
  exact (split_quest (hm.season.pull ((default : LimitStates.Inner α).rk B.U).tendsto)).mp ⟨p, n⟩

/-- The join is the real square. This uses both coordinate
tests on the *same* ultrafilter as the order comparison. -/
theorem join (ha : a.ActivatedSeed K) (hw : 0 < t.width) :
    a.P t ⊔ a.N t = a.RC t := by
  have hx := SeedGrid.plus_edge ha hw
  have hy := SeedGrid.minus_edge ha hw
  have hr := doubled (SeedGrid.real_edge ha hw)
  obtain ⟨hK, _, hm, hs⟩ := ha
  obtain ⟨l, r⟩ := SeedGrid.red hm hs hw
  exact (hr.by_tests hK hm (SeedGrid.marker B t).2 (hx.le.trans le_sup_left)
    (join_le hx hy) l.shows.toComplex (a.P t ⊔ a.N t).shows
    (two hm (reads r.pass)) (simultaneous hK hm hs hw)).symm

/-- The meet must coincide with the marker once the join
has paid for two coordinates. -/
theorem meet (ha : a.ActivatedSeed K) (hw : 0 < t.width) :
    a.P t ⊓ a.N t = B.MC t := by
  have p := SeedGrid.plus_edge ha hw
  have n := SeedGrid.minus_edge ha hw
  have r := (doubled (SeedGrid.real_edge ha hw)).length
  have e := FullBand.valuation (a.P t) (a.N t)
  rw [join ha hw] at e
  rw [two_mul, map_add] at r
  apply Eq.symm
  apply eq_of_length_le (le_inf p.le n.le)
  apply le_of_eq
  rw [← sub_eq_iff_eq_add.mpr e.symm, eq_add_of_sub_eq p.length,
    eq_add_of_sub_eq n.length, eq_add_of_sub_eq r]
  abel

end
end SectionConjecture.LogBound.ActivationPlane
