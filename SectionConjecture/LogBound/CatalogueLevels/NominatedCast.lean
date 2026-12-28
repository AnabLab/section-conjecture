import SectionConjecture.LogBound.CatalogueLevels.SlotOrder
import SectionConjecture.LogBound.CatalogueLevels.SlotEndpoints
import SectionConjecture.LogBound.CatalogueLevels.OriginalReadings
import SectionConjecture.LogBound.CatalogueLevels.SelectedCast

/-!
# One paid cast with the expression and endpoint of each issued slot

Trcal 349–366. Install the ordinary ray charts on the retained reading.
Keep the actual casts, physical books and initial seeds on those slots.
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

local instance nominatedSky : InterpolationSystem := recovery.sky
local instance nominatedCenter : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full Sampling.full Arena.Facts.holds

variable {Γ : Type} [Fintype Γ]

variable {k ε α : ℝ} {w : Regime}
  {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {h d : ℕ} {m : Request h d → Test → ℕ+}
  {e : Request h d → Test → ℝ} {X : Request h d → Test → Γ → ℝ}
  {p : Plant a.c w α Γ m}


/-- A common cast at each late replica, with any prescribed
simultaneous estimates on the same season. -/
def Readings.OneCast (R : Readings a p e X ε) : Prop :=
  letI := R.inhabited
  ∀ extra : (fest p.I p.M).Cast → Prop,
    (∀ᶠ c in p.I.season.L, extra c) →
    ∀ᶠ m : ℕ in atTop, ∃ (c : (fest p.I p.M).Cast) (hc : c.n = m + 3),
      extra c ∧ R.AtCast m c hc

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

variable {Z : Type} {F₀ : Z → Type} [∀ j, Fintype (F₀ j)]
  {ι : ∀ j, F₀ j → Type} [∀ j b, Finite (ι j b)]
  {J H : ℝ} {η : ℕ → ℝ} {M : Z → ℕ}
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
  (entry : ∀ (i : ℕ) (ν : Request (2 * f.π.a) d) (j : Test),
    frame.Γ i → Fin (n i ν (decide (j = .H))) → Z)

variable {entry} {ν : Request (2 * f.π.a) d} {j : Test} {g : frame.Γ i}
  {b₀ : Fin (n i ν (decide (j = .H)))}

variable (rays : ReferenceCharts L i)

variable (h : OrdinaryData L δ Bc) (hs : seedDomain (u := u) i)
  (he : NearSplit q L P C A δ Bc i)
  (V : ∀ ν j g b, SlotData q width δ Bc P C A ι J H η M entry i ν j g b)

variable (w : JointReading L δ Bc n (fun l _ _ => q.σ l)) (hi : i ∈ w.domain)

set_option maxHeartbeats 400000 in
/-- The same retained reading supplies the exact ordered references,
the prescribed final scalar and one cast for the entire marked book.
Additional eventual conditions are imposed before taking that cast. -/
def JointReading.NominatedCast : Prop :=
  letI := (Y.V i).c.fuel.regular
  letI := (Y.V i).laws
  (∀ ν j g b, JointReading.SlotSeed h hs w hi V ν j g b ∧
    HEq (w.issuedTests i hi rays ν j g b).val.expr ((V ν j g b).orderedExpr rays) ∧
    HEq (w.issuedTests i hi rays ν j g b).val.y ((V ν j g b).finalScalar)) ∧
  ((w.readings i hi).usingTests (w.issuedTests i hi rays)).OneCast

set_option maxHeartbeats 400000 in
/-- Apply the original slot identities before selecting the paid cast. -/
theorem JointReading.nominated_cast (same : JointReading.HasSlots h hs he w hi V) :
    JointReading.NominatedCast rays h hs V w hi := by
  let := (Y.V i).c.fuel.regular
  let := (Y.V i).laws
  unfold JointReading.NominatedCast
  constructor
  · intro ν j g b
    exact ⟨w.seed_at_slot h hs he hi V same ν j g b,
      w.issued_at_slot rays h hs he hi V same ν j g b,
      (heq_of_eq (w.issuedTests i hi rays ν j g b).2).trans
        (w.target_at_slot h hs he hi V same ν j g b)⟩
  · exact fun _ hx => ((w.readings i hi).usingTests (w.issuedTests i hi rays)).paid hx

set_option maxHeartbeats 400000 in
/-- Choose the layout and all its slots on one large set of retained
indices. At each index, keep this very choice for every later replica,
including every marking of every lift of all five readings. -/
theorem JointReading.nominated_slots
    (hz : 1 - r.window.δ / 2 ≤ z.βmax)
    (near : ∀ᶠ i in Y.L.toFilter, NearSplit q L P C A δ Bc i)
    {Day : ℕ → Type*} {Addr : ∀ i, Day i → Request (2 * f.π.a) d → Test → Type}
    (order : ∀ i (s : Day i) ν (j : Test), Addr i s ν j ≃
      frame.Γ i × Fin (n i ν (decide (j = .H))))
    (good : ∀ i, Day i → ∀ ν j g b,
      SlotData q width δ Bc P C A ι J H η M entry i ν j g b → Prop)
    (pick : ∀ᶠ i in Y.L.toFilter, ∃ s : Day i, ∀ ν j l,
      let x := order i s ν j l
      ∃ v, good i s ν j x.1 x.2 v)
    (chart : ∀ i, ReferenceCharts L i) :
    ∃ R : JointReading L δ Bc n (fun l _ _ => q.σ l),
      ∀ᶠ i in Y.L.toFilter, ∃ (hi : i ∈ R.domain)
        (s : Day i) (hs : seedDomain (u := u) i) (he : NearSplit q L P C A δ Bc i)
        (V : ∀ ν j g b, SlotData q width δ Bc P C A ι J H η M entry i ν j g b),
        JointReading.HasSlots h hs he R hi V ∧ (∀ ν j g b, good i s ν j g b (V ν j g b)) ∧
        JointReading.NominatedCast (chart i) h hs V R hi := by
  obtain ⟨R, hh⟩ := JointReading.of_slots h hz near order good pick
  refine ⟨R, ?_⟩
  filter_upwards [R.large] with i hi
  obtain ⟨s, hs, he, V, same, hg⟩ := hh i hi
  exact ⟨hi, s, hs, he, V, same, hg,
    JointReading.nominated_cast (chart i) h hs he V R hi same⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
