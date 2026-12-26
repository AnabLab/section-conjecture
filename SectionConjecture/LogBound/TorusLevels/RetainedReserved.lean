import SectionConjecture.LogBound.MarkedSelection.Retained
import SectionConjecture.LogBound.TorusLevels.Selected
import SectionConjecture.LogBound.TorusSamples.ReservedGeometry

/-!
# Ordinary torus equations on the retained schedule

Lemma 17.1 and §§17.3, 23.8. The same centres identify the issued
catalogue, both scalar tests and the cleared equations of the lift.
Use the actual outcomes and the arithmetic scale of each retained row.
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
local instance retainedReservedLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

namespace ListData

variable {U : Opens D} {u₀ : Working U} (b₀ : ListData r E B t d place pair L hv he u₀)
  (v : Level r E B t d Y b₀.frame.plan i)

open JointPlan.Centres

/-- Keep both frame estimates and the ordinary certificate at the very
embedding read from the given row. The cutoff and tolerance are those
of this particular list. -/
structure ReservedAt (C : ∀ a : v.pkt.Label, Centre v.pkt a H)
    (sel : ℕ → ℕ) (draw : (v.stage.T.retain sel).experiment.Outcome)
    (k₀ : ℕ) : Prop where
  scale : k₀ = r.round.k i
  params : v.params = b₀.params i v.pkt
  issued : b₀.Issued i v C
  original : OrdinaryLevels.Present v C b₀.order
  present : TorusSamples.Present L hv v C b₀.order
  frames :
    let p₀ := (v.basePoint sel draw).2
    ∀ a s₀, r.window.admits a s₀ →
      let m := Real.exp (b₀.tolerance * (k₀ : ℝ) ^ s₀)
      OrdinarySamples.Frames (C p₀.1) b₀.order p₀.2.1 m ∧
      TorusSamples.Frames L hv (C p₀.1) b₀.order p₀.2.1 m
  ordinary :
    let p₀ := (v.basePoint sel draw).2
    let c₀ := C p₀.1
    OrdinaryAt r.window.toBand k₀ b₀.order (TorusCharts.entries hv c₀.g (r.level i))
      (Jet.equations b₀.order (TorusSamples.reservedGenerators L (r.level i) b₀.order))
      (p₀.2.1.comp c₀.ext.toQ)

/-- Read the issued torus row on every outcome. The centres were
selected before choosing the thinning and the successful replicas. -/
theorem reserved_of_verified (pad : MarkedPivots.StableUnderPadding)
    (h : b₀.Verified i v) :
    ∃ C : ∀ a : v.pkt.Label, Centre v.pkt a H,
      ∀ (sel : ℕ → ℕ) (draw : (v.stage.T.retain sel).experiment.Outcome),
        b₀.ReservedAt v C sel draw (r.round.k i) := by
  obtain ⟨C, ⟨hp, hi, ht, hf⟩, ho, hg⟩ := h.2
  exact ⟨C, fun sel draw => ⟨rfl, hp, hi, ho, ht,
    fun a s₀ ha => ⟨hg sel draw a s₀ ha, hf sel draw a s₀ ha⟩,
    TorusSamples.pass_reserved L hv v C b₀.order pad ht sel draw⟩⟩

open OAI.NumberTheory.Transcendence.Groups TorusSamples

variable {b₀ v} {C : ∀ a : v.pkt.Label, Centre v.pkt a H} {sel : ℕ → ℕ}
    {draw : (v.stage.T.retain sel).experiment.Outcome} {k₀ : ℕ}

/-- Read the same test at every representative over this outcome.
The time series and the path markings can be supplied after the
selection. Neither enters the price test. -/
theorem ReservedAt.read (sample : b₀.ReservedAt v C sel draw k₀)
    (graph : RationalJets.ExtendsChange) (smooth : H.Smooth) (M : FI)
    (η : Fin (2 * f.π.a) ↪ τ) (ι : Fin (2 * f.π.a) ↪ Slots σ ρ f.π.a)
    (δ : Slots σ ρ f.π.a ⊕ τ → PowerSeries ℂ)
    (δ₀ : ∀ j, PowerSeries.constantCoeff (δ j) = 0)
    (ev : Even (2 * f.π.a)) (path : Reserved.Paths (2 * f.π.a)) :
    let b := (v.basePoint sel draw).2
    let g := reservedGeometry L hv graph smooth (C b.1) b.2.1 M d b₀.order η ι δ δ₀ ev path
    g.chart.ReadOrdinary r.window.toBand k₀ ∧ g.omitted d = 0 ∧
      Nat.card g.chart.pointVariables.α = Nat.card (Slots σ ρ f.π.a ⊕ τ) ∧
      (∀ other, g.chart = (reservedGeometry L hv graph smooth (C b.1) b.2.1
        M d b₀.order η ι δ δ₀ ev other).chart) ∧
      ∀ j : Fin (2 * f.π.a), j.val < 2 * f.π.a / 2 →
        MvPolynomial.constantCoeff ((g.marking true).coord (MvPolynomial.X j)) = 0 := by
  intro b g
  exact ⟨sample.ordinary,
    omitted_zero L hv graph smooth (C b.1) b.2.1 M d b₀.order η ι δ δ₀ ev path,
    rfl, fun _ => rfl, path.arc_zero ev⟩

end ListData

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}
  {P : ∀ j, ListData r E B t d place pair L hv he (w j)}

/-- At each retained depth exhibit one family of centres for the
original outcome, including its actual label and complex embedding.
The frame and minor estimates use the arithmetic scale, before the
square root used in the geometric schedule. -/
theorem retained_reserved (q : Selected P) {ha : r.Affine} {z₀ : Construction.Regime}
    {sel : ℕ → ℕ → ℕ → ℕ}
    (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
    (pad : MarkedPivots.StableUnderPadding) :
    ∃ C : ∀ j, ∀ a : (retained u₀ j).pkt.Label, Centre (retained u₀ j).pkt a H,
      ∀ j, (P (u₀.depth (j + 2))).ReservedAt (retained u₀ j) (C j)
        (thin u₀ j) (result u₀ j) ((Register.retained u₀ r.round).k j) := by
  refine Classical.axiomOfChoice
    (β := fun j => ∀ a : (retained u₀ j).pkt.Label, Centre (retained u₀ j).pkt a H)
    (r := fun j C => (P (u₀.depth (j + 2))).ReservedAt (retained u₀ j) C
      (thin u₀ j) (result u₀ j) ((Register.retained u₀ r.round).k j)) ?_
  intro j
  let b₀ := P (u₀.depth (j + 2))
  let v := retained u₀ j
  have h : b₀.Verified (MarkedLimits.index u₀ j) v := q.kept u₀ j
  obtain ⟨C, hc⟩ := b₀.reserved_of_verified v pad h
  have hs : r.round.k (MarkedLimits.index u₀ j) = (Register.retained u₀ r.round).k j := by
    rw [MarkedLimits.index, genuine u₀]
    rfl
  exact ⟨C, (congrArg (b₀.ReservedAt v C (thin u₀ j) (result u₀ j)) hs).mp
    (hc (thin u₀ j) (result u₀ j))⟩

end
end SectionConjecture.LogBound.TorusLevels
