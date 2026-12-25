import SectionConjecture.LogBound.TestedSelection.Charge
import SectionConjecture.LogBound.MarkedDraws.Payments

/-!
# The actual charged price at each receiver

Sections 17 and 23. Build the local clock on the retained cloud
and compare its prices to the projections used to charge the rows.
-/

namespace SectionConjecture.LogBound.TestedSelection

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


open RowAssembly ThermalSamples
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds


open Schanuel.Presentation PriceRows
variable {F : Prescription D} (e : Level r E B t d R F i)
  (sel : ℕ → ℕ) (u : (e.stage.T.retain sel).experiment.Outcome)
  (ν : Request (2 * f.π.a) d) (b₀ : e.params.Λ)

local notation "τ" => sel ∘ u.index

/-- The receiver observation from this very cloud. No private
angle occurs in the definition. -/
def cold (a : ℕ) : Warm (JointSampling.prime p) (e.params.charge ((τ) a) b₀) :=
  (receiver F.w e.pkt d e.params R ν b₀ ((τ) a) (e.basePoint sel u, u.sample a)).2

/-- Exact agreement, simultaneously for all private phases.
This identifies the embedding as well as the thermal price. -/
theorem receiver_eq (a j : ℕ) :
    price e.params ((τ) a) b₀ (e.pkt.atReceiver F.w d e.params (e.point sel u a j) ν) =
      ((e.basePoint sel u).2.2.2 ν, cold e sel u ν b₀ a) := rfl

variable (place : Reverse.Place p) (ht : StrictMono sel) (side : ℕ → Side)

/-- The valuation and the clock of the receiver program. -/
def charged : PriceSystem ℕ :=
  let _ := place.valuation
  system (burn u.free (ht.comp u.asc) (e.params.positive b₀)) place.phases
    (cold e sel u ν b₀) side

/-- The clock and prices in the lattice language. -/
def localEnv : @ValuedEnvironment place.valuation ℕ :=
  let _ := place.valuation
  environment (burn u.free (ht.comp u.asc) (e.params.positive b₀)) place.phases
    (cold e sel u ν b₀) side

/-- The laws apply to each of the prescribed charged systems.
Neither a further thinning nor any choice of unit is needed. -/
theorem charged_laws (q : Pair p R) (h : Equipped e q) :
    FlagTests.Ceiling R (JointSampling.prime p) (charged e sel u ν b₀ place ht side) ∧
      FlagTests.FlagTemplateLaws (charged e sel u ν b₀ place ht side) := by
  let _ := place.valuation
  apply laws _ _ _ q.loc side
  filter_upwards [local_prices e sel u q h] with a ha
  exact ha ν b₀ 0

/-- The lattice program uses the given lift of the exact
price that is evaluated at each row in §23. -/
theorem charged_eq (a j : ℕ) :
    let _ := place.valuation
    (localEnv e sel u ν b₀ place ht side).price a =
      place.phases.deluge.lift.up
        (price e.params ((τ) a) b₀
          (e.pkt.atReceiver F.w d e.params (e.point sel u a j) ν)).2 := rfl

/-- The comparison sees the arithmetic ultrafilter itself. -/
theorem filter_eq :
    (localEnv e sel u ν b₀ place ht side).U = u.cloud := rfl

end
end SectionConjecture.LogBound.TestedSelection
