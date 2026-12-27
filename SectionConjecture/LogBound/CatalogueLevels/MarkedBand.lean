import SectionConjecture.LogBound.JointPlan.Centres.RegisteredTargets
import SectionConjecture.LogBound.CatalogueLevels.SlotLinks

/-!
# Supply the issued pair of charts at an original marked position

Trcal 114–189. The assignments of marked columns to the prepared
alphabets are inputs. The centre estimate is required on exactly the
moving chart used to split the unrestricted tensor.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres.MarkedFibre

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard Grid ProbeProducts ActiveRegister
open Active Realization MeasuredFlags MarkedWires
open scoped Alphabet
local instance : Digit := ⟨2, Nat.prime_two⟩

variable {S : Flags.Survey} {sch : S.Schedule} {Z : Systems} {h d : ℕ}
  {Ω U V : Type} [AddCommGroup U] [AddCommGroup V]
  (w : Family Z.shape h d) (s i : ℕ)
  {D : Ingress Z (w.band (sch.scale i)) h d} (m : MarkedFibre D Ω) (ω : Ω)

/-- Write the two chart maps with the types of the actual band registers. -/
def atBand (eM : CTag Z.moving.α (w.band (sch.scale i)) ≃+ U)
    (eA : CTag (scalar Z).α (w.band (sch.scale i)) ≃+ V) :
    ((bandWireAt (sch := sch) w s Z.moving i).X ≃+ U) ×
      ((bandWireAt (sch := sch) w s (scalar Z) i).X ≃+ V) :=
  m.charts ω eM eA

end
end SectionConjecture.LogBound.JointPlan.Centres.MarkedFibre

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
open ProbeProducts Grid

variable {P : ℕ} {C A : ∀ i, frame.Γ i → LongBlocks W} {L q}
open ActiveRegister
attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second

variable {i : ℕ}

local notation "input₀" => ThermalSamples.input u Y.V Y.free
local notation "sch₀" => Register.schedule u r.round

open JointPlan.Centres Groups DigitWindows

variable {F : Type} [Fintype F] {ι : F → Type} [∀ z, Finite (ι z)]
    {η J ε H : ℝ} {M : ℕ} {Ω : Type}
    (w : MarkedWires.Family W.shape (2 * f.π.a) d) (b : LongBlocks W)
    (v : letI := (Y.V i).c.fuel.regular
         letI := (Y.V i).laws
         ArchSlice.Paired (Y.V i) ι (Y.V i).c.fuel.ink z η J ε (q.σ i) H M)
    (ρ : ℝ)

variable {cut : MarkedWires.Ingress W (w.band ((sch₀).scale i)) (2 * f.π.a) d}
    (m₀ : MarkedFibre cut Ω) (ω : Ω)

set_option maxHeartbeats 400000 in
/-- Install the two maps from the same marking in the raw slot,
keeping the scale, moving case and sheet of the physical layer. -/
def BandCharts.of_mark :
    letI := (Y.V i).c.fuel.regular
    letI := (Y.V i).laws
    let s := (W.shape.format width).levels r.window.lambda₀
    ∀ (eM : CTag W.moving.α (w.band ((sch₀).scale i)) ≃+ v.moving.Y)
      (eA : CTag (scalar W).α (w.band ((sch₀).scale i)) ≃+ v.scalar.Y),
    v.moving.temp.width ≤ ScaleCap.width → v.scalar.temp.width ≤ ScaleCap.width →
    let e := MarkedFibre.atBand (sch := sch₀) (U := v.moving.Y) (V := v.scalar.Y)
      w s i m₀ ω eM eA
    dist (v.y 0) (movingTarget w s input₀ P Y.g.sheet (Register.retained u r.round).k
      (fun l => (q.σ l : ℝ)) i b e.1) ≤
      ρ / 512 * (ScaleCap.width * Real.sqrt (Real.log (seedHeight u i))) →
    BandCharts Y q W width P i w b v ρ :=
  letI := (Y.V i).c.fuel.regular
  letI := (Y.V i).laws
  fun eM eA hm ha hmove =>
    ⟨MarkedFibre.atBand (sch := sch₀) (U := v.moving.Y) (V := v.scalar.Y) w
      ((W.shape.format width).levels r.window.lambda₀) i m₀ ω eM eA, hm, ha, hmove⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
