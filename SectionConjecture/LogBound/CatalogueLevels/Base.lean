import SectionConjecture.LogBound.MarkedCatalogue.Trials
import SectionConjecture.LogBound.OrdinaryLevels.One

/-!
# One experiment with ordinary, thermal and signed tests

Theorem 19.1, §17.3 and §23.8. The extra list is appended to the very same experiment.
-/

namespace SectionConjecture.LogBound.CatalogueLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres MarkedAgreement PriceRows Scales
attribute [local instance] Minors.field Minors.number Minors.finite labels_finite
variable [Finite σ] [Finite ρ]
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection OrdinarySamples

variable {d : ℕ} {Y : Roof qbar Set.univ}

open ThermalSamples RowExtension MarkedCatalogue
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {g : Frame D} {M : ℕ}
  (v : Level r E B t d Y g.plan i)
  (C : ∀ a : v.pkt.Label, Centre v.pkt a H)
  (R : ℕ) (pair : Pair p Y)

/-- The augmented experiment starts from the chosen mesh,
templates and exceptional sets. Add the ordinary list at the
actual centres and install both thermal requirements. -/
def baseLevel : Level r E B t d Y (extendFrame g 1).plan i :=
  TestedSelection.install pair (extend v (OrdinaryLevels.extra v C R))

variable [HasFullValueGroup] (pool : Fountain p)

/-- A program for the observed comparisons at one precision.
Only the prescribed arithmetic capacity M is fixed across
replicas. The entries have a common offset for each replica. -/
structure Bundle (M : ℕ) where
  series : MarkedCatalogue.Series g.work.w v.pkt d v.params Y pool M
  fits : ∀ j, ∃ L, ∀ᶠ n in atTop, (series n j).Fits g.format.env L
  table : MarkedCatalogue.Table (baseLevel v C R pair).cloud series

namespace Bundle

variable {v C R pair pool} (b : Bundle v C R pair pool M)

/-- The new experiment uses all the previous tests and adds
the signed ones. Its catalogue consists of the specified
readings at all finite thresholds. -/
def level : Level r E B t d Y (extendFrame (extendFrame g 1) M).plan i :=
  ⟨v.pkt, v.params, augmented (baseLevel v C R pair).cloud b.series, b.table.reports⟩

/-- Both temperature tests are retained on the same law. -/
theorem equipped : Equipped b.level pair :=
  TestedSelection.equipped pair (extend v (OrdinaryLevels.extra v C R))

/-- The first new entry is the entire ordinary matrix test.
No condition on the number of following entries is needed. -/
theorem present : OrdinaryLevels.Present b.level C R := by
  intro n j
  obtain ⟨x, hx⟩ := OrdinaryLevels.present v C R n j
  exact ⟨Fin.castAdd M x, (RowExtension.left (baseLevel v C R pair).cloud
    (fun n j => (b.series n j).rows) n j x).trans hx⟩

/-- Validate every cost at once. The ordinary constant and
the bounds on the programs precede any allowed loss. -/
theorem checks (he : e ≤ C₁)
    (hc : Module.finrank ℚ f.π.F * (2 * amount r H R he) ≤
      g.format.env.F * g.format.env.C ^ 2)
    (hv : Checks v.cloud pool g.format.env) :
    Checks b.level.cloud pool g.format.env := by
  have h := RowExtension.checks v.cloud _ hv (OrdinaryLevels.additional v C R pool he hc)
  have h₀ := TestedSelection.checks pair (extend v (OrdinaryLevels.extra v C R)) h
  exact MarkedCatalogue.budget (baseLevel v C R pair).cloud b.series h₀ b.fits

end Bundle

end
end SectionConjecture.LogBound.CatalogueLevels
