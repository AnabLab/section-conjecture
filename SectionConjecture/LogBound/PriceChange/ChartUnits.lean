import SectionConjecture.LogBound.PriceChange.ChartBudget
import SectionConjecture.LogBound.PriceChange.BankUnits

/-!
# Issuing the paired units on a shared chart

Trsync 35–49 and trwindow 209–221. A single passive argument
can occur in many wires of a preparation and in many markings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical

local instance chartUnitsSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice.Paired

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

variable [OriginalSpaceLaws] {k η T ε e H : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {price : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ price} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {M : ℕ} (v : ArchSlice.Paired a ι I w η T ε e H M)

variable [Arena.Facts]
    (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    (cal : WindowCalendar w k e) {r d : ℕ} {b : (fest I (melodies k η)).Cast}
    (hb : b.n = r + 3) (φ : Phases d) (D : (v.seed he inner).Disk b)

local notation "mark" => SamplingData.sample (v.sampling he inner) cal r b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) D

variable {m m' : Menu} (hm : v.moving.prep.meal.menu = m) (hm' : v.scalar.prep.meal.menu = m')

variable {f : FinitePanels.Factors (((v.sampling he inner).sample cal r b hb φ).chart D)}
    {z : UnitAddTorus (Fin d)} {R : Type} {q : ℕ} {j : PriceChange.Columns f z m m' R q}
    {t C ζ : ℝ} {u₀ : R → List ℝ}
    {fit : LeafTemplates.Fits (Sum.elim (pairSites k m m') u₀) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}

variable (A : j.Charts fit F hc K hz) {S : ℝ} (hS : 0 < S)
    (i : (((v.sampling he inner).sample cal r b hb φ).chart D).ι)
    {J L : Type} [Fintype J] [Field L] [NumberField L]
    (q₀ : v.moving.Chart J) (ξ : Bool ↪ J) (ι₀ : L →+* qbar)

variable (u : Columns.Charts.Units.TerminalUnit j i J L)

local notation "slot₀" => atSlot v.moving.prep.meal (same v.moving.prep.meal hm)
local notation "slot₁" => atSlot v.scalar.prep.meal (same v.scalar.prep.meal hm')
local notation "g₀" => (fun l => v.fullUnit q₀.wire b.n i (slot₀ l))
local notation "g₁" => (fun l => collect (counter k (melodies k v.η') b.n) i
  (fun j => v.scalar.gates b.n j i) (slot₁ l))

set_option maxHeartbeats 400000 in
/-- Descend the paired units in the order of the sampled physical chart. -/
abbrev chartUnits : Columns.Charts.Units A hS i J L :=
  Columns.Charts.pairedUnits A hS i (Equiv.refl (j.M i)) (I := J)
    (q₀.axis true) (q₀.axis false) (RingHom.id qbar) v.scalar.φ (Function.Embedding.refl _) ξ ι₀ g₀ g₁ u

local notation "bank₀" => chartUnits v he inner cal hb φ D hm hm' A hS i q₀ ξ ι₀ u

variable {ord : J → ℕ+} (heψ : ord = q₀.e)
    (heξ : ord ∘ ξ = v.scalar.ℓ.e)
    (cover : ↑v.moving.routeTest ⊆ Set.range ι₀)
    (inputs : ∀ j, (v.moving.r j).InputsOver ι₀)
    (cover' : ↑v.scalar.o.2.1 ⊆ Set.range ι₀)

include heψ heξ cover inputs cover'

set_option maxHeartbeats 400000 in
/-- The merged leaf allowance and the terminal allowance pay every
window, for the same field and the same sampled day. -/
theorem chartUnits_paid {s : GrowthBudget L ord}
    (hle : ((v.chartBudget q₀ ι₀ b.n i).rename (Function.Embedding.refl _) ord).merge
      ((v.scalarBudget ι₀ b.n i).rename ξ ord) ≤ s)
    (hu : s.Carries u) (pp : Fin (a.priceBoard cal r).board.P) :
    ((bank₀).row pp).Paid s :=
  Columns.Charts.pairedUnits_paid A hS i (Equiv.refl (j.M i)) (I := J)
    (q₀.axis true) (q₀.axis false) (RingHom.id qbar) v.scalar.φ (Function.Embedding.refl _) ξ ι₀ g₀ g₁ u
    (s := v.chartBudget q₀ ι₀ b.n i) (s' := v.scalarBudget ι₀ b.n i)
    heψ (heξ.trans v.scalar_orders)
    (v.chart_stored q₀ ι₀ b.n i cover inputs hm) (v.scalar_stored ι₀ b.n i cover' hm')
    hle hu pp

local notation "x₁" => v.scalar.ℓ.port v.scalar.place (BoundaryCosts.angles φ.u' φ.j' (z, φ.θ))

set_option maxHeartbeats 400000 in
/-- Evaluate both actions at the restricted issued ports. The leaf
comparisons are the two readings of this marking on the retained day. -/
theorem chartUnits_eval [DecidableEq J] (p₀ : Port J L .arch) (σ : qbar →+* ℂ)
    (x₀ : Port J qbar .arch) (ports : p₀.σ = σ.comp ι₀ ∧
      x₀ = ⟨σ.comp (RingHom.id qbar), p₀.z⟩ ∧
      x₁ = ⟨σ.comp v.scalar.φ, p₀.z ∘ ξ⟩)
    (reads :
      let c := (chart₀)
      letI : Fintype (c.Y.post i) := c.Y.post.toFrame.fintype i
      letI : DecidableEq (c.Y.post i) := c.Y.post.toFrame.decidableEq i
      (∀ l, ReadsBelt chart₀ (j.src l) j.θ z i (q₀.axis true) (q₀.axis false) x₀ (g₀ l)) ∧
      (∀ l, LeafGates.Reads (X := c.Y.post i) x₁ (g₁ l)
        ((j.g l).mat i) ((j.g l).back i)))
    (G : j.M ◇ (chart₀).Y.post ⇝ j.M ◇ (chart₀).Y.post)
    (hu : AbsoluteGate p₀.σ p₀.z u) (hG : G.mat i = p₀.evalM u.val) :
    (bank₀).ReadAt p₀ G :=
  Columns.Charts.pairedUnits_eval A hS i (Equiv.refl (j.M i)) (I := J)
    (q₀.axis true) (q₀.axis false) (RingHom.id qbar) v.scalar.φ (Function.Embedding.refl _) ξ ι₀ g₀ g₁ u
    (s := v.chartBudget q₀ ι₀ b.n i) (s' := v.scalarBudget ι₀ b.n i)
    heψ (heξ.trans v.scalar_orders)
    (v.chart_stored q₀ ι₀ b.n i cover inputs hm) (v.scalar_stored ι₀ b.n i cover' hm')
    p₀ σ (q₀.axis.injective.ne (by decide)) ports.1 ports.2.1 ports.2.2
    reads.1 reads.2 G hu hG

end SeedEstimates.ArchSlice.Paired

end
end SectionConjecture.LogBound
