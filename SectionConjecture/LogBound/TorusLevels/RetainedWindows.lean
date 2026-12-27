import SectionConjecture.LogBound.CatalogueLevels.WindowComparison
import SectionConjecture.LogBound.TorusLevels.IssuedPositions

/-!
# Full readings on the retained schedule

Trchoice 348–425 and trsync 100–164. Intersect the two source bounds
with the geometric comparisons before passing to the replica filter.
Use the packet positions of this same receipt.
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
local instance retainedWindowLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance retainedWindowDigit : Digit := ⟨2, Nat.prime_two⟩
local instance retainedWindowArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PriceSequence
variable {ha : r.Affine} {z₀ : Regime}
  (g : PriceSequence r E B t d place pair L hv he w) (tables : g.Registers z₀)

variable (q : Selected g.data) {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  (M : ∀ i, g.modesAt q u₀ i)
  {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)
  {S : MarkedWires.Shape} {width δ Bc : ℝ} {R₀ t₀ : ℕ}
  {slope : ℕ → ℝ} {fr : JointPlan.Frame S (2 * f.π.a) d}
  {D₀ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
    width r.window.lambda₀ slope t₀}

variable (book : ∀ i, g.Receipt q u₀ i (M i))
  (α σ : ℕ → ℚ) (mode : ℕ → ℕ)
  (refineAtIndex : ∀ i, Request (2 * f.π.a) d → Fin (g.plans (u₀.depth (i + 2))).extra)
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+} {i : ℕ}
  {alt : Request (2 * f.π.a) d → (g.plans (u₀.depth (i + 2))).Active}

open Plant.Readings
open scoped Classical
local notation "counts" => countsAt g tables q u₀ M book
local notation "placed" => Indexed g tables q u₀ M book α σ mode refineAtIndex

local notation "cal" => calendarsAt g tables q u₀ M book

open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates BoundaryCosts
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full BoundaryCosts.Sampling.full

variable {D₁ : fr.LayerDistances (ThermalSamples.input u₀ y.V y.free) y.g
    width r.window.lambda₀ (fun i => (σ i : ℝ)) t₀}
  (R : JointReading D₁ δ Bc n (fun i _ _ => (σ i : ℝ)))

set_option maxHeartbeats 400000 in
/-- The actual phase test at the retained index, before using the
two estimates on full probes. -/
def AtWindows (hi : i ∈ R.domain)
    (alt : Request (2 * f.π.a) d → (g.plans (u₀.depth (i + 2))).Active) : Prop :=
  letI := (y.V i).c.fuel.regular
  letI := (y.V i).laws
  WindowComparison (Γ := fr.Γ) (i := i) (k := (Register.schedule u₀ r.round).scale)
    (a := y.V i) (u := result u₀ i) (v := (retained u₀ i).cloud.batch)
    (alt := alt) (len := fun m l => (counts i).len l m) (R.readings i hi)
    place (retained u₀ i).reports
    (fr.presentation (Register.schedule u₀ r.round).scale width r.window.lambda₀)
    t₀ (fun m l ν a => (counts i).price l m ν (alt ν) a)
    (fun _ s => ∀ c, HEq (s.V c) (cal i (alt c.1).1))

local notation "priced" => AtWindows g tables q u₀ M y book σ R

set_option maxHeartbeats 400000 in
/-- Pass to successful replicas only after fixing the retained data. -/
theorem window_day (hi : i ∈ R.domain) (h : placed fr.Γ n i alt)
    (windows : priced hi alt)
    (hb : ∀ ν : Request (2 * f.π.a) d,
      (∀ j x, x ∈ fr.good i → |D₁.fullProbe i ν j x -
        D₁.distance i x (MeasuredFlags.Reference.probe ν j)| ≤ PassiveWindows.allowance (δ / 100) Bc / 2) ∧
      (∀ j x, |D₁.fullProbe i ν j x| ≤ Bc)) :
    SameDay g tables q u₀ M y α σ mode n R i hi := by
  let := (y.V i).c.fuel.regular
  let := (y.V i).laws
  let := (R.readings i hi).inhabited
  have pos := issued_positions g tables q u₀ M y book α σ mode refineAtIndex (fr := fr) h
  have days := WindowComparison.replicas (Γ := fr.Γ) (i := i)
    (k := (Register.schedule u₀ r.round).scale) (a := y.V i) (u := result u₀ i)
    (v := (retained u₀ i).cloud.batch) (alt := alt) (len := fun m l => (counts i).len l m)
    (ok := fun _ s => ∀ c, HEq (s.V c) (cal i (alt c.1).1))
    (R.readings i hi) place (retained u₀ i).reports
    (fr.presentation (Register.schedule u₀ r.round).scale width r.window.lambda₀)
    t₀ fr.good D₁.distance (fun m l ν a => (counts i).price l m ν (alt ν) a) windows pos hb
  exact ⟨book i, alt, h.1, days.mono fun m hm hs => ⟨h.2.2.2 m, hm hs⟩⟩

set_option maxHeartbeats 400000 in
/-- Fix the alternatives at the retained index. The original probes
are bounded over the entire fibre, with rank comparison only on the
prescribed good subset. Neither bound requires a further choice of menu. -/
theorem sameDays_of_windows
    (hr : y.g.Readings (Register.retained u₀ r.round) r.window.toBand S (2 * f.π.a) d R₀ t₀
      width r.window.lambda₀ (fun i => (σ i : ℝ)))
    (hh : Ranks.Hodge (2 * f.π.a) d R₀)
    (hw : ∀ᶠ i in y.L.toFilter, ∃ (hi : i ∈ R.domain)
        (alt : Request (2 * f.π.a) d → (g.plans (u₀.depth (i + 2))).Active),
      placed fr.Γ n i alt ∧ priced hi alt) :
    ∀ᶠ i in y.L.toFilter, ∃ hi : i ∈ R.domain, SameDay g tables q u₀ M y α σ mode n R i hi := by
  refine (hw.and (R.bounds hr hh)).mono fun i d => ?_
  exact ⟨d.1.choose, window_day g tables q u₀ M y book α σ mode refineAtIndex R d.1.choose
    d.1.choose_spec.choose_spec.1 d.1.choose_spec.choose_spec.2 d.2.2⟩

end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
