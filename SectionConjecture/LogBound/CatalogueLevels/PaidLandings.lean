import SectionConjecture.LogBound.CatalogueLevels.VisitSlots
import SectionConjecture.LogBound.SeedEstimates.RowsAtLift
import SectionConjecture.LogBound.SeedEstimates.LandingPage

/-!
# Pay a measured page at all the landings of the physical layer

Trcal 114–189 and 349–366. A single event in the original outer filter
works before deciding which lift to read. Use the same sample and the
same line of the measured square as the calibration event.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows LimitStates
open CircleSeed OrdinaryTree LeafSeat MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard HodgeState ArchSlice Transport.PeriodCalibration Matrix
open MarkedCharts MovingGates Wire.Letters
open scoped Grid Alphabet UpperHalfPlane

attribute [local instance] Arena.Facts.holds

universe u

variable {B : Type} [Fintype B] {I : B → FI} {R : B → ℕ → Type} {Λ : Type u}
    {n : Λ → FI} (r : SourceRecipe Λ)
    (b : CentralBand) (w i : ℕ) (D : FI)
    (seats : ∀ l, LeafSeat I R (fun _ : ℕ => b.preimage w) (n l))
    {a : ThermalData (w ^ 2 : ℕ)} (W : GridW a GridInputs.cap)
    {U : Type} (g : U → ∀ j (K : Region), R j K.len → ℂ → ℝ → Smooth (cols I j))
    (ℓ : PrescribedBranch ℂ) (C ε κ : ℝ)
    (Pt : a.c.fuel.A (Band.regionWire (b.band w) D).X)

local notation "pages₀" => fun l => LeafSeat.page (seats l) i
local notation "k₀" => ((w ^ 2 : ℕ) : ℝ)

/-- The pattern and payment on the measured line. Each occupied
grade retains its own return and one change through all its visits. -/
def PaysRows {N : ℕ} {H : ℝ} {L det : ℕ}
    {Tag : B → Type} {T : (Σ j, Tag j) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {β : ∀ j, MarkedBlock (P j) (cols I j.1)}
    (E : ∀ j, ArchChart (β j)) (V : ∀ j, Set (T j)) : Prop :=
    let page := r.page (b.preimage w) (pages₀)
    let Y := Band.regionWire (b.band w) D
    ∃ (φ : Pattern (r.stdWire (b.preimage w) (fun l => pageWire (n l) (b.preimage w))).X
        (Band.regionWire (b.preimage w) D).X) (y : ℂ → a.c.fuel.A Y.X),
      dist (y 0) Pt ≤ κ * √(Real.log k₀) ∧
      ∀ (ν : U) {m : ℕ} (q : Plan R m) {J : ℝ}
        (budget : Budget (cols I) m GridInputs.cap.width J
          (wireAmplitude (cols I) m J GridInputs.cap) ε)
        (probe : Probe Y.X) (t : ℝ) {σ : qbar →+* ℂ}
        (wire : ∀ j (l : Bin R j), Occupied q j l → Wire ⟨FI.of (cols I j), l.r⟩ ℓ σ)
        (letters : ∀ j (l : Bin R j) (h : Occupied q j l), (wire j l h).Letters),
      let v := Moving.ofPage budget b w D page q φ probe t
        (rowFamily (ι := cols I) q wire letters)
      Ready k₀ v.m q →
      BinTours (ι := cols I) q wire letters W E V H L det N
        (fun θ j K l => g ν j K l (swirl (ℓ.S true) θ) (rootAngle ℓ θ)) →
        ∃ (d : ∀ j (l : Bin R j), Occupied q j l → GL (cols I j) ℤ_[2])
          (paid : ∀ j (l : Bin R j), Occupied q j l → Spin → Smooth (cols I j))
          (notes : ℂ → ℝ → HodgeState.Flags (cols I) R),
          let shift := v.binShift d
          let p := v.reframe shift
          Ready k₀ p.m p.p ∧
          v.UsesBins (rootAngle ℓ) d paid shift notes ∧
          (∀ θ j K l, let x := p.marks notes (rootAngle ℓ) θ j K l
            x.Regular ∧ x.B.L < N) ∧
          SlotTours (ι := cols I) q wire letters E V k₀ p.temp.width H L det N
            (p.marks notes (rootAngle ℓ)) ∧
          SpecAt p.temp.width k₀ (ℓ.S true) C (ε/16)
            (fun z α => p.m.sample p.temp.width (p.reads W notes z α)) y
            (Set.range (rootAngle ℓ))

end SectionConjecture.LogBound.SeedEstimates.M5

namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open MeasuredFlags OAI.AlgebraicGeometry.ZilberPink.Nonstandard

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

open Schanuel HodgeBounds HodgeBounds.DiagramBounds Schanuel.ThermalPrice
open Construction BoundaryCosts PriceBounds SeedEstimates SeedEstimates.ArchSlice
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}

open Transport HodgeState CalibratedSides ChosenModes

variable {N l₀ : ℕ} (Y : PhysicalLayer u N l₀)

open Availability FlagGeneration GeometricDetection Groups PeriodBounds MarkedSystems FormalFlags
open HodgeBounds.FourierGates Transport.PeriodCalibration MarkedCharts MovingGates
open CircleSeed CircleSeed.GeometricTree CircleSeed.GeometricTree.Ordinary
open CircleSeed.GeometricTree.Ordinary.Requests M5
open Period Nonstandard Grid PadCalculus OrdinaryTree MarkedWires
open PeriodBounds.FlagInterpolation hiding ht Maps
open scoped LaurentSeries

universe z₁ v₁

local notation "sch₀" => Register.schedule u r.round
local notation "Q₀" => ThermalSamples.input u Y.V Y.free

variable {K₀ : IntermediateField ℚ ℂ} {P₀ : Desk K₀ → Prop} {d₁ E₁ : Subtype P₀}
    [Tangent.Current] {N₁ : Generators d₁} {B₁ : Tests N₁}
    {D₁ : FI} {Y₁ : EmbeddingReturn E₁.1 → PointComparison D₁}
    {F : ∀ (T : Type) [Field T], (E₁.1.A →+* T) → ModuleFlag T⸨X⸩ D₁}
    (plan : GeometricTree.Plan (GeometricTree.Plan.evaluations E₁.1) D₁ Y₁ F)
    (ad : ∀ s ∈ plan.inputs, admissible d₁ B₁.selection E₁ s)

set_option maxHeartbeats 400000 in
/-- Only occupied bins require payment. Unused grades impose no further
regularity or equality assumptions on the given return table. -/
theorem paid_landings {W : ∀ i, LocalScale ((Q₀).engine i).arena} (rep : (Q₀).Represents W)
    (wide : ∀ a, (at_code.{z₁,v₁} (B := B₁) plan ad a).2.fee < N)
    (band : CentralBand) {ε : ℝ} (he : 0 < ε) :
    let req := requests.{z₁,v₁} (B := B₁) plan ad
    let ass := fun a => at_code.{z₁,v₁} (B := B₁) plan ad a
    ∀ᶠ i in Y.L.toFilter,
      let w := (sch₀).scale i
      let reg := band.preimage w
      ∀ {A : Type} {R₁ : plan.tree.Code → ℕ → Type} (ℓ : PrescribedBranch ℂ)
        (ret : A → ∀ a (K : Region), R₁ a K.len → EmbeddingReturn E₁.1)
        (pick : ∀ a, R₁ a reg.len) (C' κ : ℝ)
        (Pt : ((Q₀).engine i).arena (Band.regionWire (band.band w) D₁).X),
      let seats := allocation plan (band := fun _ => reg) (fun a _ => pick a)
      let g := fun ν a K j => (ass a).1.atReturn ℓ (atLanding (ret ν a K j))
      let page := fun a => (seats a).page i
      AdmitsAt plan.tree.recipe page band w D₁
        (fun j => W i (j, -j)) g ℓ C' (ε / 2) κ Pt →
      (∀ ν a, let y := ret ν a reg (pick a)
        ((ass a).2.atArcs ((req a).arcsAt ℓ y)).Home ℓ
          ((ass a).1.direct ℓ (atLanding y)) ((ass a).1.direct ℓ (atLanding y))) →
      ∀ {H : ℝ} {L det : ℕ}
        {Tag : plan.tree.Code → Type} {T : (Σ j, Tag j) → Type} [∀ j, TopologicalSpace (T j)]
        {P : ∀ j, MarkedLines (T j)} {β : ∀ j, MarkedBlock (P j) (frameAt plan j.1)}
        (chart : ∀ j, ArchChart (β j)) (V : ∀ j, Set (T j)),
        PaysRows (a := Y.thermalSeed i) plan.tree.recipe band w i D₁ seats
          (Vec.line Y.g.W i 0) g ℓ C' ε κ Pt (N := N) (H := H) (L := L) (det := det) chart V := by
  intro req ass
  filter_upwards [page_at_landings.{z₁,v₁} (Q := Q₀) (B := B₁)
    plan ad rep Y.g wide band he] with i land
  intro w reg A R₁ ℓ ret pick C' κ Pt seats g page raw home H L det Tag T top P β chart V
  obtain ⟨onLine, fits⟩ := land.2.2.2 ℓ ret pick C' κ Pt raw home
  exact paid_rows_at_lift (a := Y.thermalSeed i) plan.tree.recipe band w i D₁ seats
    (Vec.line Y.g.W i 0) g ℓ C' ε κ Pt chart V he pick (fun _ => rfl)
    onLine fits land.2.2.1

end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
