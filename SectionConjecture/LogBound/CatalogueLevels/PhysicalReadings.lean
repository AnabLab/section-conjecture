import SectionConjecture.LogBound.CatalogueLevels.MarkedMeasurements
import SectionConjecture.LogBound.CatalogueLevels.NativeFrame
import SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
import SectionConjecture.LogBound.JointPlan.Centres.RowTransfer

/-!
# One physical schedule with its prescribed ordinary distances

Proof-Schedule §§4–5, Proof-ProbeGrids §6 and Theorem 19.1.
The chart estimate takes the actual product and ray distance,
before replacing the frame's metric data with real numbers.
Use the same X and Y for the probes of the rank calculation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CatalogueLevels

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

local instance physicalReadingsSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance physicalReadingsDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance physicalReadingsArena : Arena.Facts := Arena.Facts.holds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open PassiveWindows ProductDisks

namespace PhysicalLayer

variable {u} {S : MarkedWires.Shape} {width δ Bc : ℝ} {R₀ t₀ N l₀ : ℕ}
  (y : PhysicalLayer u N l₀) {σ : ℕ → ℝ} (frame : JointPlan.Frame S (2 * f.π.a) d)
  (L : frame.LayerDistances (ThermalSamples.input u y.V y.free) y.g width r.window.lambda₀ σ t₀)

/-- Geometry of the actual choices of products and reference charts.
The rough bound can depend on the schedule. Only the two registers
and their displays enter here, before the native installations. -/
structure Geometry (R₀ : ℕ) : Prop where
  fits : (frame.wires (Register.schedule u r.round).scale width r.window.lambda₀).Fits
    (Register.retained u r.round).k y.L.toFilter
  loss : Tendsto (frame.law.loss frame.good) y.L.toFilter (𝓝 0)
  ranges : ∃ M : ℕ, M + 1 ≤ N ∧
    frame.Displayed (Register.schedule u r.round).scale (Register.retained u r.round).k M
      y.L.toFilter ∧
    frame.common.Room (Register.schedule u r.round).scale (Register.retained u r.round).k M
      y.L.toFilter ∧
    frame.arc.Room (Register.schedule u r.round).scale (Register.retained u r.round).k M
      y.L.toFilter
  arc : frame.ArcOrders (Register.schedule u r.round).scale width r.window.lambda₀ y.L.toFilter
  active : frame.ActiveCosts (Register.retained u r.round).k σ y.L.toFilter
  rough : ∃ C : ℝ, ∀ᶠ i in y.L.toFilter, ∀ a j, L.distance i a j ≤ C
  probes : L.ProbesAt (Register.retained u r.round).k (Register.retained u r.round).depth
  centres : L.HasCentres (Register.retained u r.round).k (Register.retained u r.round).depth
    r.window.toBand R₀

variable {y frame L}

/-- Use the prescribed measurements on the marked layer. This gives
both the samples for Lemma 17.1 and the cap at the fixed reading time. -/
theorem Geometry.samples (g : y.Geometry frame L R₀)
    (hr : y.g.Readings (Register.retained u r.round) r.window.toBand S (2 * f.π.a) d R₀ t₀
      width r.window.lambda₀ σ) :
    let a := frame.withDistances L.distance
    a.Samples (Register.schedule u r.round).scale width r.window.lambda₀ r.window.toBand
      (Register.retained u r.round).k (Register.retained u r.round).depth R₀ t₀ y.L.toFilter ∧
    ∀ᶠ i in y.L.toFilter, ∀ b j,
      a.distance i b j ^ 2 ≤ JointPlan.Frame.distanceCap S width r.window.lambda₀ t₀ ^ 2 := by
  obtain ⟨M, hM, hd, hc, ha⟩ := g.ranges
  have hp := hr.prescribed L hM hd hc ha g.arc g.active g.fits g.probes
  have hs := hp.samples g.centres
  let w := Register.retained u r.round
  exact ⟨hs, L.bounded_of_samples r.window.positive g.fits (Register.square u r.round)
    w.increasing w.grows g.rough hs⟩

/-- For each successful replica, identify the physical program
readings directly with L.distance. The central comparison now uses
that very function at all the probes of every good sample. -/
theorem Geometry.central (g : y.Geometry frame L R₀)
    (hr : y.g.Readings (Register.retained u r.round) r.window.toBand S (2 * f.π.a) d R₀ t₀
      width r.window.lambda₀ σ)
    (hδ : 0 < δ) (hB : JointPlan.Frame.distanceCap S width r.window.lambda₀ t₀ ≤ Bc)
    (he : z.ε ≤ Book.accuracy (allowance (δ / 100) Bc / 4 / 2)
      (5 * Request.count (2 * f.π.a) d))
    (late : ∀ᶠ i in y.L.toFilter, ∀ᶠ m in atTop, (u.result (i + 2)).success m →
      NativeReplica place (retained u i).reports (thin u i) (result u i) m
        (frame.presentation (Register.schedule u r.round).scale width r.window.lambda₀)
        (Register.schedule u r.round).scale t₀ frame.law frame.good L.distance
        i (δ / 100) Bc z) :
    Nonempty (CentralFrame u S width r.window.lambda₀ R₀ t₀ δ) := by
  obtain ⟨hs, hb⟩ := g.samples hr
  have h₀ := JointPlan.Frame.distanceCap_nonneg.trans hB
  refine CentralFrame.of_native hδ h₀ he y.L y.free (frame.withDistances L.distance)
    g.fits g.loss hs (by intro c U hU a p hc; exact hc.rankChecks) ?_ ?_
  · filter_upwards [hb] with i hi a j
    exact (hi a j).trans (pow_le_pow_left₀ JointPlan.Frame.distanceCap_nonneg hB 2)
  · have hdist : (frame.withDistances L.distance).distance = L.distance :=
      funext fun i => funext fun a => funext fun j => L.withDistances_distance i a j
    rw [hdist]
    exact late

end PhysicalLayer
end
end SectionConjecture.LogBound.CatalogueLevels
