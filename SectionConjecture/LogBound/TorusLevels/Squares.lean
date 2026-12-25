import SectionConjecture.LogBound.TorusLevels.Selected
import SectionConjecture.LogBound.RowAssembly.Retain

/-!
# The torus lists keep only square cloud indices

The receiver scores are exact on the cloud indices `n` with `n + 1` a square
(`PriceRows.scored_frost_square`, which also needs its rational score condition). The manuscript
takes the cloud limit along an ultrafilter (Addendum l.483, l.936) and obtains exactness at `p` by
rounding (Addendum l.257). Restricting the cloud to the square indices is a choice of this
formalization inside that limit; it is not a step of §23.1. The torus lists start from
`RowExtension.startSquares` (`TorusSamples.initial`), and none of the later stages changes the
retained indices. So every level of a torus list, every selected list, and the retained indices
of every schedule keep only square indices.

* `ListData.level_keep`: the level of a torus list keeps exactly the square indices.
* `ListData.keep_of_verified`: so does every verified level.
* `selected_keep`: so does every level of a selected list.
* `retained_isSquare`: on every schedule of a selected list, the retained cloud indices are
  eventually square indices.
-/

namespace SectionConjecture.LogBound.TorusLevels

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
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  {L : RationalRows.ListBound H (F.slots ρ f.π.a)} {hv : V.Fits B}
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
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

namespace ListData

variable {U : Opens D} {u₀ : Working U} (b₀ : ListData r E B t d place pair L hv he u₀)

/-- **The level of a torus list keeps exactly the square cloud indices.** -/
theorem level_keep (i : ℕ) (ht : b₀.threshold ≤ i) (hw : MarkedLimits.Accurate r D b₀.watch i)
    (P : Packet r E D B U.W t i u₀.w.q) (C : ∀ a : P.Label, Centre P a H) (j n : ℕ) :
    (b₀.level i ht hw P C).cloud.keep j n ↔ IsSquare (n + 1) := Iff.rfl

variable {b₀}

/-- **A verified level keeps exactly the square cloud indices.** It is the issued level. -/
theorem keep_of_verified {v : Level r E B t d Y b₀.frame.plan i} (h : b₀.Verified i v) (j n : ℕ) :
    v.cloud.keep j n ↔ IsSquare (n + 1) := by
  obtain ⟨-, C, ⟨-, ⟨ht, hw, hv⟩, -⟩, -⟩ := h
  rw [← hv]
  exact b₀.level_keep i ht hw v.pkt C j n

end ListData

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}
  {P : ∀ j, ListData r E B t d place pair L hv he (w j)}

/-- **Every level of a selected list keeps exactly the square cloud indices.** -/
theorem selected_keep (q : Selected P) (i m : ℕ) (hi : q.lists.allowed i m) (j n : ℕ) :
    (q.lists.level i m hi).cloud.keep j n ↔ IsSquare (n + 1) :=
  ListData.keep_of_verified (q.satisfies i m hi) j n

/-- **The retained cloud indices are square indices.** On every schedule of a selected torus list,
eventually along the retained cloud, the thinned cloud index `n` has `n + 1` a square. -/
theorem retained_isSquare (q : Selected P) {ha : r.Affine} {z : Construction.Regime}
    {sel : ℕ → ℕ → ℕ → ℕ} (hs : (RowAssembly.Lists.design ha q.costs z).plan.Selected sel)
    (u : ((RowAssembly.Lists.design ha q.costs z).plan.experiments sel).s.Schedule) (j : ℕ) :
    ∀ᶠ l in (result u j).cloud, IsSquare (thin u j ((result u j).index l) + 1) := by
  filter_upwards [keeps u hs j 0] with l hl
  exact (selected_keep q _ _ _ 0 _).1 hl

end
end SectionConjecture.LogBound.TorusLevels
