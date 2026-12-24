import SectionConjecture.LogBound.CatalogueLevels.Fill
import SectionConjecture.LogBound.CatalogueLevels.Offsets

/-!
# Preliminary tests at a fixed packet

Section 23.8 and the quantifiers of Addendum Lemma 10 as corrected in A-1. Require estimates only on moving tests over arbitrary subsequences.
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

variable {g : Frame D} {M : ℕ} [HasFullValueGroup]
  {pool : Fountain p} {env : Envelope}
  {v : Level r E B t d Y g.plan i}
  {C : ∀ a : v.pkt.Label, Centre v.pkt a H} {R : ℕ} {pair : Pair p Y}

/-- Actual finite readings and the series of arithmetic comparisons
from which they are read. Before adjoining the ordinary cost the
price assertions concern one moving test at a time. -/
structure Raw (v : Level r E B t d Y g.plan i)
    (C : ∀ a : v.pkt.Label, Centre v.pkt a H) (R : ℕ) (pair : Pair p Y)
    (pool : Fountain p) (env : Envelope) (M : ℕ) where
  series : MarkedCatalogue.Series g.work.w v.pkt d v.params Y pool M
  table : MarkedCatalogue.Table (baseLevel v C R pair).cloud series
  common : ∀ j, ∀ u : ℕ → ℕ, StrictMono u → ∀ x : ∀ m, (series (u m) j).I,
    ∃ L : ℝ, ∃ᶠ m in atTop, ∃ a s, r.window.admits a s ∧
      ((series (u m) j).common (x m)).Fits env L a s
  arc : ∀ j, ∀ u : ℕ → ℕ, StrictMono u → ∀ y : ∀ m, (series (u m) j).J,
    ∃ L : ℝ, ∃ᶠ m in atTop,
      r.window.admits ((series (u m) j).α (y m)) ((series (u m) j).σ (y m)) ∧
        ((series (u m) j).arc (y m)).Fits env L

/-- Combine and enlarge the price estimates for this single list.
The replica offsets have no effect on the table of readings. -/
def Raw.bundle (z : Raw v C R pair pool env M) {f₀ L : ℝ}
    (he : g.format.env = allowance env f₀ L) : Bundle v C R pair pool M where
  series := z.series
  table := z.table
  fits j := by
    rw [he]
    exact combine z.series j f₀ L (z.common j) (z.arc j)

end
end SectionConjecture.LogBound.CatalogueLevels
