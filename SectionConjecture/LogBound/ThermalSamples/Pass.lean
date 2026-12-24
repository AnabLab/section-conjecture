import SectionConjecture.LogBound.ThermalSamples.Suite
import SectionConjecture.LogBound.ThermalSamples.Scale
import SectionConjecture.LogBound.RowAssembly.Outcome

/-!
# Transport the marked sample to the actual thermal level

Section 23.8, Lemma 23.2. The prescribed prices concern the
unrotated part of the arithmetic sample.
-/

namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling Construction
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection

open RowAssembly FlagTests Schanuel.ThermalPrice
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {F : Prescription D} (e : Level r E B t d R F i)
  (sel : ℕ → ℕ) (u : (e.stage.T.retain sel).experiment.Outcome)


variable (q : Pair p R)

local notation "τ" => sel ∘ u.index

/-- The thermal requirement on a marked level, before choosing
any thinning map or successful replica. -/
def Equipped : Prop := Includes F.w e.pkt d e.params R q e.cloud.T

/-- All the template conditions hold along the very same
ultrafilter as the row bounds. The replica used to obtain this
fact is no longer present in the assertion. -/
theorem pass (h : Equipped e q) :
    ∀ᶠ a in u.cloud, ∀ j,
      (e.basePoint sel u, u.sample a) ∉ miss F.w e.pkt d e.params R q ((τ) a) j := by
  obtain ⟨n, hn⟩ := u.often.exists
  filter_upwards [e.templates sel u hn 0] with a ha j hj
  exact ha (h _ n (Set.mem_iUnion.mpr ⟨j, hj⟩))

/-- The observed complex price as a dependent sequence on the
original days. -/
def oil (a : ℕ) : Thermal (tick ((τ) a)) :=
  (arch F.w e.pkt d e.params R ((τ) a) (e.basePoint sel u, u.sample a)).2

/-- Changing the private phase never changes this price. -/
theorem same (a j : ℕ) :
    oil e sel u a = decode _ (e.point sel u a j).1.2.1 := rfl

/-- One realization of all the thermal template laws uses the
actual prices of the retained sample, at this very arithmetic
scale. -/
theorem setup (h : Equipped e q) (ht : StrictMono sel) :
    Nonempty (Sample (r.round.k i) u.cloud (τ) (oil e sel u)) := by
  apply sample q.top (e.pkt.two (w := F.w)) u.free (ht.comp u.asc)
  filter_upwards [pass e sel u q h] with a ha
  exact not_not.mp (ha none)

/-- At the receiver use the same day, the same marked embedding
and the requested charge. All coordinates can be tested
simultaneously, without extracting a new ultrafilter. -/
theorem local_prices (h : Equipped e q) :
    ∀ᶠ a in u.cloud, ∀ ν b j,
      decode _ ((e.point sel u a j).1.2.2 ν b) ∈
        q.loc.good (tick ((τ) a)) (e.params.charge ((τ) a) b) := by
  filter_upwards [pass e sel u q h] with a ha ν b j
  exact not_not.mp (ha (some (ν, b)))

end
end SectionConjecture.LogBound.ThermalSamples
