import SectionConjecture.LogBound.TorusLevels.RequestTrials
import SectionConjecture.LogBound.TorusLevels.CommonCast
import SectionConjecture.LogBound.TorusLevels.GateTrial

/-!
# Trials of the actual registered packet

Trchoice 407–416 and trsync 100–176. The request comparisons use the
physical sample at the chosen packet, including both receipt equalities.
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
local instance requestPacketLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance requestPacketDigit : Digit := ⟨2, Nat.prime_two⟩
local instance requestPacketArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace GateSequence

variable {z₀ : Regime}
variable (b : GateSequence r E B t d Y H w z₀) (φ : b.PhysicalMatching L hv place pair he)
  (q : Selected (b.priced L hv place pair he (b.toMatching φ)).data)
  {ha : r.Affine} {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)

open PriceSequence MarkedWindows

variable (M : ∀ i, (b.priced L hv place pair he (b.toMatching φ)).modesAt q u₀ i)
  {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)
  {S : MarkedWires.Shape} {width δ Bc : ℝ} {R₀ t₀ : ℕ}
  {fr : JointPlan.Frame S (2 * f.π.a) d}

variable (book : ∀ i, (b.priced L hv place pair he (b.toMatching φ)).Receipt q u₀ i (M i))
  (σ : ℕ → ℚ)
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+} {i : ℕ}
  {alt : Request (2 * f.π.a) d →
    ((b.priced L hv place pair he (b.toMatching φ)).plans (u₀.depth (i + 2))).Active}

open Plant.Readings Schanuel.ThermalPrice
open scoped Classical

open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates BoundaryCosts
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance packetTrialSky : InterpolationSystem := recovery.sky
local instance packetTrialRecenter : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full BoundaryCosts.Sampling.full

variable {D₁ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
    width r.window.lambda₀ (fun i => (σ i : ℝ)) t₀}
  (R : JointReading D₁ δ Bc n (fun i _ _ => (σ i : ℝ)))

set_option maxHeartbeats 400000 in
/-- At the selected packet pass the actual reports and reading to each
request. The decay bounds and cutoff are common to the two signs. -/
def RequestTrialsAt (hi : i ∈ R.domain)
    (alt : Request (2 * f.π.a) d →
      ((b.priced L hv place pair he (b.toMatching φ)).plans (u₀.depth (i + 2))).Active) : Prop :=
  let P := (retained u₀ i).pkt
  let C := (book i).centres
  let _ := place.valuation
  let d₀ := u₀.depth (i + 2)
  let idx := q.lists.index (u₀.index (i + 2)) d₀
  let dn := (b.priced L hv place pair he (b.toMatching φ)).data d₀
  let a₁ := b.entries d₀ idx (book i).start (book i).accurate P C
  let x := a₁.programs
  let c := (baseLevel (dn.base idx P C).level C dn.order pair).cloud
  let hr := (x.priced L hv place pair he C).loss
  let V₀ : Level r E B t d Y dn.frame.plan idx :=
    ⟨P, dn.params idx P, augmented c (x.rows.series place.phases),
      ((x.rows.table place.phases c hr).matched
        (Prescribed.matching hr (x.padded
          (φ d₀ idx (book i).start (book i).accurate P C)))).reports⟩
  ∀ thin₁ (out : (V₀.stage.T.retain thin₁).experiment.Outcome)
    (hm : StrictMono thin₁) (hsq : ∀ᶠ l in out.cloud, IsSquare (thin₁ (out.index l) + 1)),
  dn.Matched V₀ thin₁ out C →
  letI := (y.V i).c.fuel.regular
  letI := (y.V i).laws
  let K := (Register.schedule u₀ r.round).scale
  let η := δ / 100
  let mult := fun ν (j : Test) => n i ν (decide (j = .H))
  V₀ = retained u₀ i → thin₁ = thin u₀ i → HEq out (result u₀ i) →
  ∀ {T : ∀ l, Thermal (VolumeComparison.tick ((thin₁ ∘ out.index) l))}
    (sam : ThermalSamples.Sample (((K i) ^ 2 : ℕ) : ℝ) out.cloud (thin₁ ∘ out.index) T)
    [sam.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws sam.c.fuel.C)]
    {p₀ : Plant sam.c z₀ (Book.accuracy (allowance η Bc / 4 / 2)
      (5 * Request.count (2 * f.π.a) d)) (fr.Γ i) mult}
    (A : Plant.Readings sam p₀ (fun _ _ => (σ i : ℝ)) (D₁.fullProbe i) (allowance η Bc)),
    HEq sam (y.V i) → HEq A (R.readings i hi) →
    ∃ (I : Request (2 * f.π.a) d → LogBound.Test → Type) (tails : ∀ ν z, I ν z → Volume.Decay)
      (hη : 0 < η) (herr : (b.lists d₀).plan.error = η ^ 2 / 12)
      (ht : ∀ ν z t, (tails ν z t).start ≤ (b.lists d₀).plan.cutoff ∧
        (tails ν z t).bound (b.lists d₀).plan.cutoff ^ 2 ≤ 2 * (b.lists d₀).plan.error),
      PreparedPlan.Entries.RequestTrials a₁ (hr := hr) (κ := K) (i₀ := i) (Γ := fr.Γ) (u := out)
        hm hsq alt I tails hη herr ht (φ d₀ idx (book i).start (book i).accurate P C)
        A (fr.presentation K width r.window.lambda₀) t₀
        (fun _ s => ∀ c, HEq (s.V c)
          (calendarsAt (b.priced L hv place pair he (b.toMatching φ))
            (b.registers φ) q u₀ M book i (alt c.1).1))

set_option maxHeartbeats 400000 in
/-- Synchronize the trials on the chosen packet (trsync 100–176).
Unpack the replay of the registered packet and keep its exact scale, chart,
calendar and tails. In a lemma on `PreparedPlan.Entries`, choose the cast predicates
per request and intersect them on the common season. Intersect the bounds on
successful replicas on `atTop` separately. At a prepared chart pick the phases
of the five tests for each request together, then complete the family by using
that choice at its own request. Apply `Entries.fixed_phase` with the same receiver
lists and its stabilized orders to obtain `Entries.LiveTrial`. Return the result
with the original alternative and reading to `trials_of_picks`. -/
theorem trials_of_requests (hi : i ∈ R.domain)
    (live : RequestTrialsAt b φ q u₀ M y book σ R hi alt) :
    TrialsAt b φ q u₀ M y book σ R hi alt := by
  let := place.valuation
  intro thin₁ out hm hsq matched K η mult eq et eu T sam _ _ p₀ A es ea
  obtain ⟨I, tails, hη, herr, ht, run⟩ := live thin₁ out hm hsq matched eq et eu sam A es ea
  exact ⟨I, tails, hη, herr, ht,
    PreparedPlan.Entries.RequestTrials.live _ hm hsq alt I tails hη herr ht _ A _ _ _ run⟩

end GateSequence
end
end SectionConjecture.LogBound.TorusLevels
