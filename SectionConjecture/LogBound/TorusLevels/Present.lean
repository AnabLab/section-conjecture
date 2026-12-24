import SectionConjecture.LogBound.TorusSamples.Start
import SectionConjecture.LogBound.CatalogueLevels.Joint

/-!
# The graph row stays at its original address

Section 23.8, Theorem 19.1. Appending the original matrix test,
thermal conditions and signed comparisons retains every graph test
already present on the input cloud.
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
  {H : D.ListOnOpen z α K e}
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


variable {g : Frame D} {M : ℕ} [HasFullValueGroup] {pool : Fountain p}
  {v : Level r E B t d Y g.plan i}
  {C : ∀ a : v.pkt.Label, Centre v.pkt a H} {R : ℕ} {pair : Pair p Y}

omit [IsAlgClosed k] in
/-- Both extensions preserve the earlier positions. In between
them the thermal requirements leave the row functions unchanged. -/
theorem retain (b : Bundle v C R pair pool M)
    (h : TorusSamples.Present L hv v C R) :
    TorusSamples.Present L hv b.level C R := by
  intro n j
  obtain ⟨x, hx⟩ := h n j
  have he := RowExtension.left v.cloud (OrdinaryLevels.extra v C R) n j x
  exact ⟨Fin.castAdd M (Fin.castAdd 1 x),
    (RowExtension.left (baseLevel v C R pair).cloud
      (fun n j => (b.series n j).rows) n j _).trans (he.trans hx)⟩

end
end SectionConjecture.LogBound.TorusLevels
