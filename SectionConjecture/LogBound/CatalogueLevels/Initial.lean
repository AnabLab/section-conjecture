import SectionConjecture.LogBound.CatalogueLevels.Base
import SectionConjecture.LogBound.CatalogueLevels.Budget

/-!
# The initial format and the unaltered cloud

Sections 19 and 23.8. Enlarge the price constant before choosing the packet.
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


/-- Enlarge only the price constants of a given signed collection.
The number of comparisons and the order of Taylor tests may
depend on the list precision. -/
def initial (r : Stages f C₁) (H : D.ListOnOpen z α K e) (R : ℕ) (he : e ≤ C₁)
    (V : Opens D) (w : Working V) (watch : Finset D.S) (env : Envelope) : Frame D :=
  ⟨V, w, ⟨0, allowance env (Module.finrank ℚ f.π.F) (amount r H R he),
    le_max_right _ _, watch⟩⟩

variable {g : Frame D} (h₀ : g.format.count = 0)
  (P : Packet r E D B g.want.W t i g.work.w.q)
  (d : ℕ) (v : Parameters) (Y : Roof qbar Set.univ)

/-- The packet, parameters and mesh are already fixed here.
There are no paid comparisons or exclusions yet. -/
def emptyContent : Content g d Y P :=
  let rows : ∀ n, ℕ → Fin g.format.count → Entry (P.draw g.work.w d v Y n) :=
    fun _ _ j => Fin.elim0 (Fin.cast h₀ j)
  ⟨v, start rows, noReports (start rows)⟩

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The empty list has zero charge on the whole mesh sequence. -/
theorem empty_checks [HasFullValueGroup] (pool : Fountain p) :
    Checks (emptyContent h₀ P d v Y).cloud pool g.format.env :=
  start_checks _ fun _ j => Fin.elim0 (Fin.cast h₀ j)

end
end SectionConjecture.LogBound.CatalogueLevels
