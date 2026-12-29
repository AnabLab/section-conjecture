import SectionConjecture.LogBound.CatalogueLevels.SlotLinks
import SectionConjecture.LogBound.SeedEstimates.PreparedIssue

/-!
# The band charts of an issued occurrence

Trchoice 348–425 and 407–421, trmark 189–220 and 298–318, trcal 114–189. The paired
reading of the issue of an ordinary occurrence (`SeedEstimates.M5.PreparedIssue.pair`)
gives a paid pair at the slot together with both band charts (`BandCharts`): the chart maps
are the two band maps of the issue, and the moving disk is close to the nominated point of
the slot, which is the moving target before the chart change (`movingTarget`).
-/

set_option autoImplicit false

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

local instance preparedChartsInterpolationSystem : InterpolationSystem := recovery.sky
local instance preparedChartsGlobalRecentering : GlobalRecentering := GlobalRecentering.holds
local instance preparedChartsOriginalSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance preparedChartsArenaFacts : Arena.Facts := Arena.Facts.holds

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

open PassiveWindows ProductDisks

variable {N l₀ : ℕ} {Y : PhysicalLayer u N l₀}
  {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (q : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)
variable {W : MarkedWires.Systems} {width : ℝ} {P : ℕ} {i : ℕ}

open ProbeProducts Grid ActiveRegister JointPlan.Centres Groups DigitWindows
attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second
  OAI.AlgebraicGeometry.ZilberPink.Tangent.Edge.current

local notation "input₀" => ThermalSamples.input u Y.V Y.free
local notation "sch₀" => Register.schedule u r.round

set_option maxHeartbeats 400000 in
/-- **The band charts of an issued occurrence** (trchoice 348–425 and 407–421, trmark
189–220 and 298–318, trcal 114–189). Let `iss` be the issue of an occurrence, with the band
maps from the moving and scalar band wires of the family `w`. Take the issue-time bounds,
the sample estimates and the measured inputs of a reading `rd` at the constants `K`, with
the exponent `q.σ i`, the calibration `η`, the cost `H`, the size `M₁` and the tolerance
`ρ`. Take the measured inputs at the nominated point of the blocks `B₀`. Then there is a
pair with the re-read programs of the issue and both band charts at `B₀`, of every size
`M₂ = M₁`. -/
def BandCharts.IssuedPair : Prop :=
  ∀ {F₀ : ArchSlice.OccurrenceFormat} {J ε : ℝ}
    {x : F₀.Entry ((((sch₀).scale i) ^ 2 : ℕ) : ℝ) J ε}
    (w : MarkedWires.Family W.shape (2 * f.π.a) d) (B₀ : LongBlocks W)
    (iss : M5.PreparedIssue x
      (bandWireAt (sch := sch₀) w ((W.shape.format width).levels r.window.lambda₀)
        W.moving i).X
      (bandWireAt (sch := sch₀) w ((W.shape.format width).levels r.window.lambda₀)
        (scalar W) i).X)
    (K : M5.PairConstants) {η H ρ : ℝ} {M₁ M₂ : ℕ} (hM : M₁ = M₂)
    (grid : letI := (Y.V i).c.fuel.regular
      letI := (Y.V i).laws
      Transport.PeriodCalibration.GridW (SeedEstimates.retained (Y.V i)) GridInputs.cap)
    {ℓ' : FourierGates.PrescribedBranch ℂ} {σ' : qbar →+* ℂ} {S : F₀.Y → ℝ}
    {rd : iss.Read ℓ' σ' S}
    (adm : M5.PairAdmission iss z (K.fix (q.σ i : ℝ) η H M₁ ρ))
    (smp : letI := (Y.V i).c.fuel.regular
      letI := (Y.V i).laws
      M5.PairSample iss (Y.V i) grid (K.fix (q.σ i : ℝ) η H M₁ ρ))
    (meas : letI := (Y.V i).c.fuel.regular
      letI := (Y.V i).laws
      M5.PairMeasured iss (Y.V i) (Y.V i).c.fuel.ink grid (K.fix (q.σ i : ℝ) η H M₁ ρ) rd
        (((input₀).engine i).arena.shift
          (LongBlocks.movingPoint B₀ (Y.g.sheet i) P ((Register.retained u r.round).k i)
            (q.σ i : ℝ)
            ((w.labels ((W.shape.format width).levels r.window.lambda₀) (sch₀).scale).region i))
          (-ScaleCap.l)))
    {B' : Type} [Fintype B'] {ι' : B' → Type} [∀ j, Finite (ι' j)]
    (blocks : iss.B = B') (columns : HEq (CircleSeed.OrdinaryTree.LeafSeat.cols iss.I) ι'),
    letI := (Y.V i).c.fuel.regular
    letI := (Y.V i).laws
    ∃ v : ArchSlice.Paired (Y.V i) ι' (Y.V i).c.fuel.ink z η J ε (q.σ i) H M₂,
      entryPrograms v.moving v.scalar = entryPrograms rd.moving rd.scalar ∧
      Nonempty (BandCharts Y q W width P i w B₀ v ρ)

set_option maxHeartbeats 400000 in
/-- The pair of an issued occurrence supplies both band charts. Naming the proposition
keeps the dependent measurement and grid types out of the theorem search index. -/
theorem BandCharts.of_issue :
    BandCharts.IssuedPair q (W := W) (width := width) (P := P) (i := i) := by
  intro F₀ J ε x w B₀ iss K η H ρ M₁ M₂ hM grid ℓ' σ' S rd adm smp meas B' _ ι' _ blocks columns
  subst hM
  let regular := (Y.V i).c.fuel.regular
  let laws := (Y.V i).laws
  have pr := M5.PreparedIssue.pair adm smp meas blocks columns
  exact ⟨pr.choose, pr.choose_spec.1,
    ⟨⟨(pr.choose_spec.2.choose, pr.choose_spec.2.choose_spec.choose),
      pr.choose_spec.2.choose_spec.choose_spec.2.2.1,
      pr.choose_spec.2.choose_spec.choose_spec.2.2.2.1,
      pr.choose_spec.2.choose_spec.choose_spec.2.2.2.2⟩⟩⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
