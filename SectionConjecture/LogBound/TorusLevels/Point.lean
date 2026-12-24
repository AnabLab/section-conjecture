import SectionConjecture.LogBound.TorusLevels.Front
import SectionConjecture.LogBound.TorusCharts.Same

/-!
# The torus coordinates of an existing receiver

Lemmas 21.4 and 21.5 and §23.8. The same map from the
algebraic closure evaluates both sets of entries.
-/

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  (L : RationalRows.ListBound H (F.slots ρ f.π.a)) (hv : V.Fits B)
  [Finite σ] [Finite ρ] [Finite τ]
attribute [local instance] TorusSamples.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability


variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}


open MarkedAgreement MarkedTransfer MarkedLimits
variable {Z : Prescription D} (v : Level r E B t d Y Z i)
  (C : ∀ a : v.pkt.Label, Centre v.pkt a H)
  (sel : ℕ → ℕ) (o₀ : (v.stage.T.retain sel).experiment.Outcome)
  (ν : Request (2 * f.π.a) d)

/-- The marked graph, its equations and all of their Taylor
matrices at one specified representative. -/
def GraphAt (j : v.pkt.point.C.sample.R.reps) : Prop :=
  let p₀ := (v.basePoint sel o₀).2
  let ψ := (p₀.2.2 ν).comp (C p₀.1).ext.toQ
  let X := TorusCharts.entries hv (C p₀.1).g (r.level i)
  let Z := Sum.elim (localEntries v.pkt u z j) (target hv v.pkt j)
  ψ ∘ X = Z ∧
    ∀ R : ℕ,
      (∀ b, MvPolynomial.aeval Z (L.rows (r.level i) R b) = 0) ∧
      ∀ d : ℕ, (matrix d (algebraMap k k) X (L.rows (r.level i) R)).map ψ =
        matrix d (algebraMap k ℂ_[p]) Z (L.rows (r.level i) R)

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- Extend the existing agreement by uniqueness for the
cleared equations. No further restriction on the representative. -/
theorem graphAt {j : v.pkt.point.C.sample.R.reps}
    (hk : Contains E L.ground.field) (h : AgreesAt v C sel o₀ ν j) :
    GraphAt L hv v C sel o₀ ν j :=
  TorusCharts.same hv F _ L _ hk (v.records sel o₀ ν) j h.1

end
end SectionConjecture.LogBound.TorusLevels
