import SectionConjecture.LogBound.CatalogueLevels.NominatedFrame
import SectionConjecture.LogBound.TorusLevels.Admissible

/-!
# Original marked products on the nominated frame

The block table stays fixed while the two seats vary over the original fibre.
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

open ProbeProducts Grid

variable (P : ℕ) (C A : ∀ i, frame.Γ i → LongBlocks W)

variable {L q P C A}

open JointPlan.Centres MarkedWires TorusLevels.PriceSequence

local notation "scale₀" => Flags.Survey.Schedule.scale (Register.schedule u r.round)
local notation "rounded" => Scales.Rounded.k (Register.retained u r.round)
local notation "slope₀" => (fun j => (q.σ j : ℝ))

/-- Trwindow 92–122 and trrank 293–360, with the simultaneous markings of
the addendum, Proposition 16. For the table from `nominated_landings`,
both distance comparisons and the two original products hold on the same
retained set. The seats may be specified after choosing this set, so
different slots may use distinct markings of the same lift. -/
theorem NominatedFrame.near_original {R₀ : ℕ}
    (nom : Y.NominatedFrame (Z := W) frame P width slope₀ R₀ C A)
    (ordinary : OrdinaryData L δ Bc) (H : Ranks.Hodge (2 * f.π.a) d R₀)
    (gr : Y.g.Readings (Register.retained u r.round) r.window.toBand W.shape
      (2 * f.π.a) d R₀ t₀ width r.window.lambda₀ slope₀) :
    ∀ᶠ i in Y.L.toFilter, NearSplit q L P C A δ Bc i ∧
      ∀ (x : frame.Γ i)
        (mc : Seat W (frame.common.band (scale₀ i)) (2 * f.π.a) d)
        (ma : Seat W (frame.arc.band (scale₀ i)) (2 * f.π.a) d),
        mc.R.central = frame.common.view (scale₀ i) →
        ma.R.central = frame.arc.view (scale₀ i) →
        let levels := (W.shape.format width).levels r.window.lambda₀
        FullLift.Original Y.g frame.common levels P rounded slope₀ i (frame.mainFlags i x)
          (C i x) mc.marking mc.ω
          (frame.splitCommon Y.g P rounded slope₀ width r.window.lambda₀ C i x) ∧
        FullLift.Original Y.g frame.arc levels P rounded slope₀ i (frame.arcFlags i x)
          (A i x) ma.marking ma.ω
          (frame.splitArc Y.g P rounded slope₀ width r.window.lambda₀ A i x) := by
  have near : ∀ᶠ i in Y.L.toFilter, NearSplit q L P C A δ Bc i :=
    ordinary.nearSplit H gr nom.room nom.ranged nom.full nom.reads
  filter_upwards [near, nom.full, nom.reads] with i hi full read
  refine ⟨hi, ?_⟩
  intro x mc ma hc₀ ha₀
  let levels := (W.shape.format width).levels r.window.lambda₀
  have flags := read x (Set.eq_univ_iff_forall.mp full x)
  exact ⟨FullLift.original_of_split Y.g frame.common levels P rounded slope₀ i
      _ _ mc.marking mc.ω hc₀ flags.1,
    FullLift.original_of_split Y.g frame.arc levels P rounded slope₀ i
      _ _ ma.marking ma.ω ha₀ flags.2⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
