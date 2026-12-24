import SectionConjecture.LogBound.OrdinaryLevels.Start
import SectionConjecture.LogBound.OrdinaryLevels.Recorded

/-!
# An ordinary test at each fixed list depth

Sections 17.3 and 23.8. Impose the frame estimate before choosing any of the late packets.
-/

namespace SectionConjecture.LogBound.OrdinaryLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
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

open ThermalSamples RowExtension
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds


variable (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
  (B : Disk l.T ℂ_[p]) (t d : ℕ) (Y : Roof qbar Set.univ) (place : Reverse.Place p)
  (A : SmallDivision.Patch T ℂ_[p]) (H : D.ListOnOpen z α K e) (R : ℕ) (pair : Pair p Y)
  (he : e ≤ C₁) (V : Opens D) (w : Working V) (watch : Finset D.S)

/-- At a fixed list depth all sufficiently late packets meet
the prescribed precision at the ordinary place. Include both
thermal templates and the chosen parameter family. -/
theorem one (hs : A.ball.s ⊆ B.s) (hr : B.r ≤ A.ball.r)
    (hw : V.W ⊆ MarkedJets.domain H) {ε : ℝ} (hε : 0 < ε)
    (params : ℕ → Parameters) :
    Fill r E B t d Y place (extendFrame (blank r H R he V w watch) 1) (fun i v =>
      Recorded v R ε H ∧ Equipped v pair ∧ v.params = params i) := by
  apply record R ε H hε
  let _ := place.valuation
  have h := initial r E B t d Y place A H R pair he V w watch hs hr hw
    (fun i _ => params i)
  filter_upwards [h] with i hi ha P
  obtain ⟨v, hv, ht, hc, hp⟩ := hi ha P
  exact ⟨v, hv, hc, ht, hp⟩

end
end SectionConjecture.LogBound.OrdinaryLevels
