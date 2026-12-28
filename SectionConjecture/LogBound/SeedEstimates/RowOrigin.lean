import SectionConjecture.LogBound.TorusSamples.SampledReference
import SectionConjecture.LogBound.SeedEstimates.RowOutputs

/-!
# Origin of the unpadded Hodge datum

Changing the arc marking preserves the chart. The origin remembers
the actual sampled row, its comparison with a reference and the
injection used to pad its equations.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusSamples.Reserved

open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres

/-- The original Hodge datum and injection, before padding. -/
inductive RowOrigin {sh : MarkedWires.Shape} {h R : ℕ} {v : Place}
    (row : Row sh h R v) {T : FI} (embed : row.chart.equationGenerators.α ↪ T.α) (d : ℕ) :
    ∀ {S : MarkedWires.Shape} {J : Ranks.Hodge h d R} (A : HodgeData S J),
      (A.jets.equationGenerators.α ↪ T.α) → Prop where
  | sampled {e : Even h} {w : Place} (source : LiftGeometry sh e R w)
      (path : Paths h) (arc : PeriodMarking e)
      (ranks : source.chart.SameRanks (row.sampled path arc).chart)
      (omitted : (row.sampled path arc).omitted d = source.omitted d) (hR : 0 < R) :
      RowOrigin row embed d
        (source.data (row.sampled path arc) d 0 0 0 0 0 ranks omitted hR) embed

end SectionConjecture.LogBound.TorusSamples.Reserved
