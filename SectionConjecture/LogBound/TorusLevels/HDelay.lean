import SectionConjecture.LogBound.TorusLevels.HDays
import SectionConjecture.LogBound.TorusLevels.DirectSlices

/-!
# Delay for the H blocks of a registered design

At the packet input of Coverage.assemble, hold fixed the prescription, margin and growth
before choosing any common delay. Use the same rows to supply both the trace cover and
the retained comparisons for the receiver (trmean 190–268).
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
local instance registeredHDelayLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance registeredHDelayDigit : Digit := ⟨2, Nat.prime_two⟩
local instance registeredHDelayArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PreparedPlan

open OperandLetters OperandSheets PricePlan JointPlan.Centres OperandCosts
open PriceChange.RoleSlots

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime} (a : PreparedPlan r E B t w₁ z₀)

variable {a} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w₁.w.q}

namespace DirectCommon

variable {Δ : Type} [Fintype Δ] {r₀ : ℕ} {charge : ℝ}
    {V₀ : IntermediateField ℚ qbar} [FiniteDimensional ℚ V₀]
    {c : a.DirectCommon U₁ lifts i hi P d}

/-- Forget the delay in the instruction table, preserving the calendar and both banks. -/
def HBlocks.atDay (h : c.HBlocks Δ r₀ charge V₀)
    (n j : ℕ) (hn : c.counts.start j ≤ n) (ν : Request (2 * f.π.a) d) (y₀ : a.plan.Active) :
    HDay a hi P (c.spread.generic.table lifts).prescription c.η Δ r₀ charge n j ν y₀ where
  lead := h.lead n j hn ν y₀
  inside := h.inside n j hn ν y₀
  axes := h.axes n j hn ν y₀
  arc := h.arc n j hn ν y₀
  common := h.common n j hn ν y₀

variable (keep : ∀ {T₀ η n j ν y₀}, HDay a hi P T₀ η Δ r₀ charge n j ν y₀ → Prop)

/-- Preserve the information on the actual daily banks after registration. -/
def HBlocks.Keeps (h : c.HBlocks Δ r₀ charge V₀) : Prop :=
  ∀ n j hn ν y₀, keep (h.atDay n j hn ν y₀)

variable (Y V₀)

set_option maxHeartbeats 400000 in
/-- The H delay depends on the calendar and the prices and is independent of the ordinary
banks. Any larger delay gives both the registered blocks and their covered slices. -/
theorem hblocks_of_days
    (spread : SpreadFrames U₁ (2 * f.π.a) d a.plan.Active)
    {R : TraceRows.Region f.π.a} {C c₀ Emax η growth : ℝ}
    (hC : 0 < C) (hc : 0 < c₀) (hη : 0 < η)
    (htr : a.trace = TraceBounds.ofControl R hC hc Emax)
    (eventual : ∀ j ν y₀, ∃ off : P.Label → ℝ × ℝ, ∀ᶠ n in atTop,
      ∀ hn : rawStart a hi P (spread.generic.table lifts).prescription j ≤ n,
        ∃ day : HDay a hi P (spread.generic.table lifts).prescription η Δ r₀ charge n j ν y₀,
          keep day ∧ BanksCover Y hη day.lead day.inside R hC hc Emax ∧
          ∀ ℓ, day.Paid hn growth ℓ (off ℓ)) :
    ∃ delayH : ℕ → ℕ, ∀ c : a.DirectCommon U₁ lifts i hi P d,
      delayH ≤ c.delay → c.spread = spread → c.η = η → c.cost.growth = growth →
      ∀ o : c.Ordinary, ∃ h : c.HBlocks Δ r₀ charge V₀, h.Keeps keep ∧ Slices o h Y := by
  obtain ⟨s, hs⟩ := HDays.collect (a := a) (hi := hi) (P := P)
    (T₀ := (spread.generic.table lifts).prescription) (η := η) (Δ := Δ)
    (r₀ := r₀) (charge := charge) (growth := growth)
    (fun day => keep day ∧ BanksCover Y hη day.lead day.inside R hC hc Emax) (by
      intro j ν y₀
      obtain ⟨off, h⟩ := eventual j ν y₀
      refine ⟨off, ?_⟩
      filter_upwards [h] with n hn
      intro hr
      obtain ⟨day, hday, cover, pay⟩ := hn hr
      exact ⟨day, ⟨hday, cover⟩, pay⟩)
  refine ⟨s.delay, ?_⟩
  intro c hdelay hsp hη₀ hgr o
  subst spread η growth
  refine ⟨s.blocks c hdelay V₀, ?_, slices_of_banks o _ hC hc htr ?_⟩
  · intro n j hn ν y₀
    exact (hs n j ((hdelay j).trans (packetCounts.ready hn).1) (raw_ready c hn) ν y₀).1
  · intro n j hn ν y₀
    exact (hs n j ((hdelay j).trans (packetCounts.ready hn).1) (raw_ready c hn) ν y₀).2

end DirectCommon
end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
