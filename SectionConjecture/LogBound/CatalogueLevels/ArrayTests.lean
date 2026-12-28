import SectionConjecture.LogBound.CatalogueLevels.SlotOrder
import SectionConjecture.LogBound.CatalogueLevels.SlotEndpoints
import SectionConjecture.LogBound.CatalogueLevels.OriginalReadings
import SectionConjecture.LogBound.CatalogueLevels.SelectedCast

/-!
# Prescribed tests on the original marked array

Trcal 349–366. Pass from a retained reading to the array of its
selected slots before preparing the chart at any replica.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Plant

noncomputable section

open Filter Topology OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests BoundaryCosts
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks PriceBounds Schanuel.ThermalPrice
open PassiveWindows FinitePanels
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance testsSky : InterpolationSystem := recovery.sky
local instance testsCenter : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full Sampling.full Arena.Facts.holds

variable {Γ : Type}

variable {k ε α : ℝ} {w : Regime}
  {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {h d : ℕ} {m : Request h d → Test → ℕ+}
  {e : Request h d → Test → ℝ} {X : Request h d → Test → Γ → ℝ}
  {p : Plant a.c w α Γ m}

/-- Transport a complete family of tests with its reading when the
underlying plant is identified. Keep both the specified expressions
and their final scalar targets. -/
private theorem Readings.on_issued (R : Readings a p e X ε)
    (t : ∀ ν j g b, {u : Physical.CentreTest (p.seed ν j g b) ε (X ν j g) //
      u.y = R.target ν j g b})
    (p₀ : Plant a.c w α Γ m) (same : p = p₀)
    (expr : ∀ ν j g b, SeedExpr ((p₀.seed ν j g b).Y × (p₀.seed ν j g b).Y'))
    (value : ∀ ν j g b, a.c.fuel.A (p₀.seed ν j g b).Y')
    (form : ∀ ν j g b, HEq (t ν j g b).val.expr (expr ν j g b))
    (target : ∀ ν j g b, HEq (R.target ν j g b) (value ν j g b)) :
    ∃ R₀ : Readings a p₀ e X ε, HEq R₀ R ∧
      ∃ tests : ∀ ν j g b, {u : Physical.CentreTest (p₀.seed ν j g b) ε (X ν j g) //
        u.y = R₀.target ν j g b}, HEq tests t ∧
        ∀ ν j g b, (tests ν j g b).val.expr = expr ν j g b ∧
          R₀.target ν j g b = value ν j g b := by
  subst p₀
  exact ⟨R, HEq.rfl, t, HEq.rfl, fun ν j g b =>
    ⟨eq_of_heq (form ν j g b), eq_of_heq (target ν j g b)⟩⟩

end
end SectionConjecture.LogBound.Plant

namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer

noncomputable section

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
attribute [local instance] Physical.mask_full BoundaryCosts.Sampling.full

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

open PassiveWindows ProductDisks

variable {N l₀ : ℕ} {Y : PhysicalLayer u N l₀}
  {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (q : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)
variable {W : MarkedWires.Systems} {width δ Bc : ℝ} {t₀ : ℕ}
  {frame : JointPlan.Frame W.shape (2 * f.π.a) d}
  (L : frame.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
    width r.window.lambda₀ (fun i => (q.σ i : ℝ)) t₀)

local notation "tol" => allowance (δ / 100) Bc
open ProbeProducts Grid SurfaceEnergy.JetCost

variable {P : ℕ} {C A : ∀ i, frame.Γ i → LongBlocks W} {L q}
open ActiveRegister
attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second

variable {i : ℕ}

local notation "input₀" => ThermalSamples.input u Y.V Y.free
local notation "sch₀" => Register.schedule u r.round
local notation "acc" => Book.accuracy (tol / 4 / 2) (5 * Request.count (2 * f.π.a) d)

set_option maxHeartbeats 400000 in
/-- Transfer of the issued tests to the exact array used in the two trials. -/
def JointReading.ArrayTests : Prop :=
  ∀ {Z : Type} {F₀ : Z → Type} [∀ j, Fintype (F₀ j)]
  {ι : ∀ j, F₀ j → Type} [∀ j b, Finite (ι j b)]
  {J H : ℝ} {η : ℕ → ℝ} {M : Z → ℕ}
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
  {entry : ∀ (i : ℕ) (ν : Request (2 * f.π.a) d) (j : Test),
    frame.Γ i → Fin (n i ν (decide (j = .H))) → Z}
  (rays : ReferenceCharts L i)
  (h : OrdinaryData L δ Bc) (hs : seedDomain (u := u) i)
  (he : NearSplit q L P C A δ Bc i)
  (V : ∀ ν j g b, SlotData q width δ Bc P C A ι J H η M entry i ν j g b)
  (w : JointReading L δ Bc n (fun l _ _ => q.σ l)) (hi : i ∈ w.domain),
  JointReading.HasSlots h hs he w hi V →
    letI := (Y.V i).c.fuel.regular
    letI := (Y.V i).laws
    let p₀ := (movingArray (entry := entry) (hs := hs) (h := h)
      (fun ν j g b => SlotData.link h hs he (V ν j g b))).issue h.seed_accuracy hs
    ∃ R : Plant.Readings (Y.V i) p₀ (fun _ _ => (q.σ i : ℝ)) (L.fullProbe i) tol,
      HEq R (w.readings i hi) ∧
      ∃ tests : ∀ ν j g b,
        {t : Physical.CentreTest (p₀.seed ν j g b) tol (L.fullProbe i ν j g) //
          t.y = R.target ν j g b},
        HEq tests (w.issuedTests i hi rays) ∧
        ∀ ν j g b,
          (tests ν j g b).val.expr = (V ν j g b).orderedExpr rays ∧
          R.target ν j g b = (V ν j g b).finalScalar

set_option maxHeartbeats 400000 in
/-- Keep the full family, including discarded lifts. -/
theorem JointReading.array_tests :
    JointReading.ArrayTests (L := L) (q := q) (P := P) (δ := δ) (Bc := Bc)
      (C := C) (A := A) (i := i) := by
  intro Z F₀ hF ι hι J H η M n entry rays h hs he V w hi same
  let := (Y.V i).c.fuel.regular
  let := (Y.V i).laws
  intro p₀
  have eq : (w.planted i hi).1 = p₀ := congrArg Sigma.fst same
  exact Plant.Readings.on_issued (w.readings i hi) (w.issuedTests i hi rays) p₀ eq
    (fun ν j g b => (V ν j g b).orderedExpr rays)
    (fun ν j g b => (V ν j g b).finalScalar)
    (w.issued_at_slot rays h hs he hi V same)
    (w.target_at_slot h hs he hi V same)

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
