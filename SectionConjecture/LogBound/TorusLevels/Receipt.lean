import SectionConjecture.LogBound.TorusLevels.JointExperiment

/-!
# Return to the packet of a chosen receipt

For #2098, trchoice 348–425. Once a receipt has been used to fix positions,
the comparisons at successful phases must use that receipt's packet and centres.
The induction below keeps the original family of centres as an argument to the
motive and the matching, including when other centres could have issued the level.
-/

set_option autoImplicit false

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
local instance receiptLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance receiptDigit : Digit := ⟨2, Nat.prime_two⟩
local instance receiptArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PriceSequence

variable (g : PriceSequence r E B t d place pair L hv he w)
  (q : Selected g.data) {ha : r.Affine} {z₀ : Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)


variable {g q u₀} {i : ℕ} {M : g.modesAt q u₀ i}

local notation "day₀" => u₀.depth (i + 2)
local notation "place₀" => q.lists.index (u₀.index (i + 2)) day₀
local notation "data₀" => g.data day₀

/-- Keep the very centres already used for the register and the alternative. -/
theorem Receipt.replay (book : g.Receipt q u₀ i M) (issued : g.Issued q u₀ i M)
    {R : ∀ (v : Level r E B t d Y (data₀).frame.plan place₀), (∀ a : v.pkt.Label, Centre v.pkt a H) →
      ∀ t : ℕ → ℕ, (v.stage.T.retain t).experiment.Outcome → Prop}
    (step :
      let v := (data₀).level place₀ book.start book.accurate (retained u₀ i).pkt book.centres
      ∀ t (u : (v.stage.T.retain t).experiment.Outcome), StrictMono t →
        (∀ᶠ l in u.cloud, IsSquare (t (u.index l) + 1)) →
        (data₀).Matched v t u book.centres → R v book.centres t u) :
    R (retained u₀ i) book.centres (thin u₀ i) (result u₀ i) := by
  let v := (data₀).level place₀ book.start book.accurate (retained u₀ i).pkt book.centres
  have transfer (v' : Level r E B t d Y (data₀).frame.plan place₀) (he : v = v')
      (C : ∀ a : v'.pkt.Label, Centre v'.pkt a H) (hc : HEq book.centres C) :
      ∀ t (u : (v'.stage.T.retain t).experiment.Outcome), StrictMono t →
        (∀ᶠ l in u.cloud, IsSquare (t (u.index l) + 1)) →
        (data₀).Matched v' t u C → R v' C t u := by
    cases he
    cases eq_of_heq hc
    exact step
  exact transfer _ book.level book.centres HEq.rfl _ _ issued.1 issued.2.1 book.matched

end PriceSequence

namespace GateSequence

variable {z₀ : Regime}
variable {b : GateSequence r E B t d Y H w z₀} {φ : b.PhysicalMatching L hv place pair he}
  {q : Selected (b.priced L hv place pair he (b.toMatching φ)).data}
  {ha : r.Affine} {sel : ℕ → ℕ → ℕ → ℕ}
  {u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule} {j : ℕ}

local notation "plan₀" => b.priced L hv place pair he (b.toMatching φ)

set_option maxHeartbeats 400000 in
/-- Specialize the replay to the registered row. The centres and matching in the
cell calculation are literally those of the receipt used for the original orders. -/
theorem replay {M} (book : (plan₀).Receipt q u₀ j M) (issued : (plan₀).Issued q u₀ j M)
    {R : ∀ (v : Level r E B t d Y
        ((plan₀).data (u₀.depth (j + 2))).frame.plan
        (q.lists.index (u₀.index (j + 2)) (u₀.depth (j + 2)))),
      (∀ a : v.pkt.Label, Centre v.pkt a H) →
      ∀ t₁ : ℕ → ℕ, (v.stage.T.retain t₁).experiment.Outcome → Prop}
    (step :
      let P := (retained u₀ j).pkt
      let C := book.centres
      let _ := place.valuation
      let n := u₀.depth (j + 2)
      let i := q.lists.index (u₀.index (j + 2)) n
      let dn := (plan₀).data n
      let x := (b.entries n i book.start book.accurate P C).programs
      let c := (baseLevel (dn.base i P C).level C dn.order pair).cloud
      let hr := (x.priced L hv place pair he C).loss
      let v : Level r E B t d Y dn.frame.plan i :=
        ⟨P, dn.params i P, augmented c (x.rows.series place.phases),
          ((x.rows.table place.phases c hr).matched
            (Prescribed.matching hr (x.padded (φ n i book.start book.accurate P C)))).reports⟩
      ∀ t₁ (u₁ : (v.stage.T.retain t₁).experiment.Outcome), StrictMono t₁ →
        (∀ᶠ l in u₁.cloud, IsSquare (t₁ (u₁.index l) + 1)) →
        dn.Matched v t₁ u₁ C → R v C t₁ u₁) :
    R (retained u₀ j) book.centres (thin u₀ j) (result u₀ j) :=
  book.replay issued (R := R) step

end GateSequence
end
end SectionConjecture.LogBound.TorusLevels
