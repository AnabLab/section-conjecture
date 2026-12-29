import SectionConjecture.LogBound.BoundaryCosts.Link
import SectionConjecture.LogBound.BoundaryCosts.PaidMarkings
import SectionConjecture.LogBound.CatalogueLevels.OrdinaryChoices

/-!
# The five full readings from the issued seeds

Trcal 45–55 and 114–189, trsync 179–186 and Proof-PrescribedRows §5.
Work on one retained physical layer and one choice of ordinary products.
Before picking any phase, keep the seed, its sampling data and the link
to this product together at each marking of each lift. Only the rank
comparison discards bad lifts.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit CAT
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Filter Construction BoundaryCosts JointPlan Realization PassiveWindows ProductDisks
open Schanuel.ThermalPrice
open OAI.AlgebraicGeometry.ZilberPink.Grid SurfaceEnergy.JetCost
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

section
variable {k : ℝ} {c : GateScale k} [c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
  {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {w : Regime} {α : ℝ}
  {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z]

private theorem centreTest_mpr_y {s : Seeds I M w α} {η u v : ℝ}
    (h : Physical.CentreTest s η u = Physical.CentreTest s η v)
    (q : Physical.CentreTest s η v) (e : u = v) : (Eq.mpr h q).y = q.y := by
  subst v
  rfl

/-- The installed scalar target is exactly the endpoint nominated for Taylor.
Translating both distances to obtain the test does not change this point. -/
theorem Link.test_y {s : Seeds I M w α} {x r : c.fuel.A Z} {η : ℝ}
    (l : Link s x η) {n t : ℕ} (hr : ProbeReadings.AtDepth n t r) : (l.test hr).y = l.v := by
  unfold Link.test
  dsimp only
  refine (centreTest_mpr_y _ _ ?_).trans ((centreTest_mpr_y _ _ ?_).trans rfl)
  · rw [← c.fuel.A.dist_shift_shift x r (-ScaleCap.l)]
  · let q := hr.choose
    have hq : q.ray c.fuel.A ScaleCap.l (t * ScaleCap.width) = r := hr.choose_spec.2
    have he : c.fuel.A.shift r (-ScaleCap.l) = q.ray c.fuel.A 0 (t * ScaleCap.width) := by
      rw [← hq, FlagMetric.RayCharts.shift_ray, add_neg_cancel]
    rw [he]

open MeasuredFlags

variable {W : Type} [PeriodBounds.Alphabet W] [AddCommGroup W] {η : ℝ}
  {s : Seeds I M w α} {x : c.fuel.A Z} {y : c.fuel.A W}

/-- The endpoint in the register dictated by the test. -/
def Link.endpoint (j : Test)
    (l : if j = .H then Link s y η else Link s x η) : c.fuel.A s.Y' := by
  cases j <;> exact Link.v l

end

namespace Plant

variable {k η J α ε : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {h d : ℕ} {Γ : Type} {m : Request h d → Test → ℕ+}
  {e : Request h d → Test → ℝ}
  {Z W : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z]
  [PeriodBounds.Alphabet W] [AddCommGroup W]

/-- The two original programs for every marking with geometric links on
those very seeds, before any phases or windows are chosen. -/
abbrev Linked (a : ThermalSamples.Sample k U τ T) [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)] (w : Regime) (α ε : ℝ)
    (m : Request h d → Test → ℕ+) (e : Request h d → Test → ℝ)
    (common : Γ → a.c.fuel.A Z) (arc : Γ → a.c.fuel.A W) :=
  Σ p : Plant a.c w α Γ m,
    ∀ ν j x (b : Fin (m ν j)),
      let s := p.seed ν j x b
      Subtype fun _ : (if j = .H then Link s (arc x) ε else Link s (common x) ε) =>
        Physical.SamplingData (a := a) s (e ν j)

/-- Supply only the links on the issued programs. The sampling certificates
come from the same programs, including the same private slot. -/
def Linked.ofIssue (common : Γ → a.c.fuel.A Z) (arc : Γ → a.c.fuel.A W)
    (v : ∀ ν j, Γ → Fin (m ν j) → SeedEstimates.Paired a a.c.fuel.ink w η J α (e ν j))
    (ha : 0 < α)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    (links : ∀ ν j x (b : Fin (m ν j)),
      let s := (v ν j x b).seed ha inner
      if j = .H then Link s (arc x) ε else Link s (common x) ε) :
    Linked a w α ε m e common arc :=
  ⟨Plant.issue v ha inner, fun ν j x b => ⟨links ν j x b, Plant.samples v ha inner ν j x b⟩⟩

end Plant

namespace CatalogueLevels.PhysicalLayer
open SAV AV SmallDivision Counterexample.Coordinates.Prepared PeriodBounds.ExactCosts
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

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

open PassiveWindows ProductDisks

variable {u} {S : MarkedWires.Shape} {width δ Bc : ℝ} {R₀ t₀ N l₀ : ℕ}
  {y : PhysicalLayer u N l₀}
  {σ : ℕ → ℝ} {frame : JointPlan.Frame S (2 * f.π.a) d}
  {L : frame.LayerDistances (ThermalSamples.input u y.V y.free) y.g width r.window.lambda₀ σ t₀}

/-- The sampling and comparison witnesses on one and the same array.
The marking count has not yet been multiplied by the number of windows. -/
abbrev Planted (L : frame.LayerDistances (ThermalSamples.input u y.V y.free) y.g
    width r.window.lambda₀ σ t₀) (δ Bc : ℝ) (i : ℕ)
    (n : Request (2 * f.π.a) d → Test → ℕ+) (e : Request (2 * f.π.a) d → Test → ℝ) :=
  letI := (y.V i).c.fuel.regular
  letI := (y.V i).laws
  let η := allowance (δ / 100) Bc
  let α := Book.accuracy (η / 4 / 2) (5 * Request.count (2 * f.π.a) d)
  Plant.Linked (y.V i) z α η n e (L.common i) (L.arc i)

/-- Conditions on the ordinary representatives, independent of the marking counts. -/
structure OrdinaryData (L : frame.LayerDistances (ThermalSamples.input u y.V y.free) y.g
    width r.window.lambda₀ σ t₀) (δ Bc : ℝ) : Prop where
  small : 0 < δ
  budget : JointPlan.Frame.sourceCap S width r.window.lambda₀ t₀ ≤ Bc
  displays : y.Displays frame width σ
  products : L.AllProductCaps
  ordinary : ProbeReadings.OrdinaryRays frame (ThermalSamples.input u y.V y.free)
    width r.window.lambda₀ t₀ L.rayF L.rayE L.rayGraph L.rayV L.rayH
  speed : L.RayBounds (raySpeed S width r.window.lambda₀ t₀)

/-- Choose one witness at each index of a fixed large set. -/
structure LargeFamily (U : Filter ℕ) (valid : Prop) (P : ℕ → Type*) where
  conditions : valid
  domain : Set ℕ
  large : ∀ᶠ i in U, i ∈ domain
  planted : ∀ i, i ∈ domain → P i

/-- Ordinary readings on the entire lift population and the corresponding
array at each index of one large set. The four common tests have the same
number of markings. The arc count may differ. -/
abbrev JointReading (L : frame.LayerDistances (ThermalSamples.input u y.V y.free) y.g
    width r.window.lambda₀ σ t₀) (δ Bc : ℝ)
    (n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+)
    (e : ℕ → Request (2 * f.π.a) d → Test → ℝ) :=
  LargeFamily y.L.toFilter (OrdinaryData L δ Bc)
    (fun i => Planted L δ Bc i (fun ν j => n i ν (decide (j = .H))) (e i))

/-- Apply the chart test at the original product, even on a discarded lift.
Only H reads the arc register, and only V varies its ray with the request. -/
private def JointReading.entry {n e} (w : JointReading L δ Bc n e) (i : ℕ) (hi : i ∈ w.domain)
    (ν : Request (2 * f.π.a) d) (j : Test) (a : frame.Γ i)
    (b : Fin (n i ν (decide (j = .H)))) :
    letI := (y.V i).c.fuel.regular
    letI := (y.V i).laws
    {q : Physical.CentreTest ((w.planted i hi).1.seed ν j a b)
      (allowance (δ / 100) Bc) (L.fullProbe i ν j a) //
      q.y = Link.endpoint j ((w.planted i hi).2 ν j a b).1} := by
  letI := (y.V i).c.fuel.regular
  letI := (y.V i).laws
  have rays := w.conditions.ordinary i
  let l := ((w.planted i hi).2 ν j a b).1
  cases j with
  | H => exact ⟨Link.test l rays.2.2.2.2, Link.test_y l rays.2.2.2.2⟩
  | F => exact ⟨Link.test l rays.1, Link.test_y l rays.1⟩
  | E => exact ⟨Link.test l rays.2.1, Link.test_y l rays.2.1⟩
  | graph => exact ⟨Link.test l rays.2.2.1, Link.test_y l rays.2.2.1⟩
  | V => exact ⟨Link.test l (rays.2.2.2.1 ν), Link.test_y l (rays.2.2.2.1 ν)⟩

/-- The chart on this very marking at the full reading. -/
def JointReading.test {n e} (w : JointReading L δ Bc n e) (i : ℕ) (hi : i ∈ w.domain)
    (ν : Request (2 * f.π.a) d) (j : Test) (a : frame.Γ i)
    (b : Fin (n i ν (decide (j = .H)))) :
    letI := (y.V i).c.fuel.regular
    letI := (y.V i).laws
    Physical.CentreTest ((w.planted i hi).1.seed ν j a b)
      (allowance (δ / 100) Bc) (L.fullProbe i ν j a) :=
  (w.entry i hi ν j a b).1

/-- The same product and ray choices satisfy both source bounds and the
comparison with the prescribed rank distances on the good set. -/
theorem JointReading.bounds {n e} (w : JointReading L δ Bc n e)
    (h : y.g.Readings (Register.retained u r.round) r.window.toBand S (2 * f.π.a) d R₀ t₀
      width r.window.lambda₀ σ) (H : Ranks.Hodge (2 * f.π.a) d R₀) :
    ∀ᶠ i in y.L.toFilter, (∀ a j, L.distance i a j ^ 2 ≤ Bc ^ 2) ∧
      ∀ ν : Request (2 * f.π.a) d,
        (∀ j a, a ∈ frame.good i →
          |L.fullProbe i ν j a - L.distance i a (Reference.probe ν j)| ≤ allowance (δ / 100) Bc / 2) ∧
        (∀ j a, |L.fullProbe i ν j a| ≤ Bc) :=
  w.conditions.displays.source_bounds w.conditions.products w.conditions.speed h H
    (div_pos w.conditions.small (by norm_num)) w.conditions.budget

/-- Keep any further identifications of the issued gates with the actual
preparations when selecting a single array for every later test.
The predicate can also enforce the same resets at all markings. -/
theorem JointReading.assemble {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
    {e : ℕ → Request (2 * f.π.a) d → Test → ℝ}
    (hδ : 0 < δ) (hb : JointPlan.Frame.sourceCap S width r.window.lambda₀ t₀ ≤ Bc)
    (g : y.Displays frame width σ) (hp : L.AllProductCaps)
    (ho : ProbeReadings.OrdinaryRays frame (ThermalSamples.input u y.V y.free)
      width r.window.lambda₀ t₀ L.rayF L.rayE L.rayGraph L.rayV L.rayH)
    (hv : L.RayBounds (raySpeed S width r.window.lambda₀ t₀))
    (extra : ∀ i, Planted L δ Bc i (fun ν j => n i ν (decide (j = .H))) (e i) → Prop)
    (h : ∀ᶠ i in y.L.toFilter, ∃ p, extra i p) :
    ∃ w : JointReading L δ Bc n e, ∀ i hi, extra i (w.planted i hi) := by
  let A := {i | ∃ p, extra i p}
  let choose (i : ℕ) (hi : i ∈ A) := Classical.choose (show ∃ p, extra i p from hi)
  exact ⟨⟨⟨hδ, hb, g, hp, ho, hv⟩, A, h, choose⟩,
    fun i hi => Classical.choose_spec (show ∃ p, extra i p from hi)⟩

namespace JointReading

variable {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
  {e : ℕ → Request (2 * f.π.a) d → Test → ℝ}
  (w : JointReading L δ Bc n e) (i : ℕ) (hi : i ∈ w.domain)

omit [NumberField f.π.F] [Algebra f.π.F ℂ] in
private theorem lifts_nonempty : Nonempty (frame.Γ i) := by
  by_contra h
  rw [not_nonempty_iff] at h
  simpa using frame.law.total i

/-- The sampling data and the five tests refer to the same entry.
Use `(w.readings i hi).paid` to choose one cast after intersecting with
all further eventual conditions on the programs. -/
def readings :
    letI := (y.V i).c.fuel.regular
    letI := (y.V i).laws
    Plant.Readings (y.V i) (w.planted i hi).1 (e i) (L.fullProbe i)
      (allowance (δ / 100) Bc) := by
  letI := (y.V i).c.fuel.regular
  letI := (y.V i).laws
  have hε := allowance_pos (div_pos w.conditions.small (by norm_num : (0 : ℝ) < 100))
    (JointPlan.Frame.sourceCap_nonneg.trans w.conditions.budget)
  exact ⟨lifts_nonempty (frame := frame) i, hε, fun ν j a b => ((w.planted i hi).2 ν j a b).2,
    fun ν j a b => Link.endpoint j ((w.planted i hi).2 ν j a b).1, w.entry i hi⟩

end JointReading

namespace Planted

variable {i : ℕ} {n : Request (2 * f.π.a) d → Test → ℕ+}
  {e : Request (2 * f.π.a) d → Test → ℝ}

/-- Apply the chart test at the original product, even on a discarded lift.
Only H reads the arc register, and only V varies its ray with the request. -/
private def entry (P : Planted L δ Bc i n e)
    (ho : ProbeReadings.OrdinaryRays frame (ThermalSamples.input u y.V y.free)
      width r.window.lambda₀ t₀ L.rayF L.rayE L.rayGraph L.rayV L.rayH)
    (ν : Request (2 * f.π.a) d) (j : Test) (a : frame.Γ i) (b : Fin (n ν j)) :
    letI := (y.V i).c.fuel.regular
    letI := (y.V i).laws
    {q : Physical.CentreTest (P.1.seed ν j a b) (allowance (δ / 100) Bc) (L.fullProbe i ν j a) //
      q.y = Link.endpoint j (P.2 ν j a b).1} := by
  letI := (y.V i).c.fuel.regular
  letI := (y.V i).laws
  have rays := ho i
  let l := (P.2 ν j a b).1
  cases j with
  | H => exact ⟨Link.test l rays.2.2.2.2, Link.test_y l rays.2.2.2.2⟩
  | F => exact ⟨Link.test l rays.1, Link.test_y l rays.1⟩
  | E => exact ⟨Link.test l rays.2.1, Link.test_y l rays.2.1⟩
  | graph => exact ⟨Link.test l rays.2.2.1, Link.test_y l rays.2.2.1⟩
  | V => exact ⟨Link.test l (rays.2.2.2.1 ν), Link.test_y l (rays.2.2.2.1 ν)⟩

/-- Install all five full readings for this one issued array. The allowance
only needs a nonnegative parameter. The array and its marking counts can
be fixed before the replica tail, separately at each retained index. -/
def readings (P : Planted L δ Bc i n e) (hδ : 0 < δ) (hB : 0 ≤ Bc)
    (ho : ProbeReadings.OrdinaryRays frame (ThermalSamples.input u y.V y.free)
      width r.window.lambda₀ t₀ L.rayF L.rayE L.rayGraph L.rayV L.rayH) :
    letI := (y.V i).c.fuel.regular
    letI := (y.V i).laws
    Plant.Readings (y.V i) P.1 e (L.fullProbe i) (allowance (δ / 100) Bc) := by
  letI := (y.V i).c.fuel.regular
  letI := (y.V i).laws
  have hε := allowance_pos (div_pos hδ (by norm_num : (0 : ℝ) < 100)) hB
  exact ⟨JointReading.lifts_nonempty (frame := frame) i, hε, fun ν j a b => (P.2 ν j a b).2,
    fun ν j a b => Link.endpoint j (P.2 ν j a b).1, entry P ho⟩

end Planted

end CatalogueLevels.PhysicalLayer
end SectionConjecture.LogBound
end
