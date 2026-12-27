import SectionConjecture.LogBound.CatalogueLevels.InstalledRays
import SectionConjecture.LogBound.CatalogueLevels.RealizedLayer

/-!
# The physical comparison with prescribed choices

Proof-Schedule §§4–5, Proof-ProbeGrids §6 and trrank 293–360.
After the lifts and displays are fixed, the ordinary product caps
and the size estimates for the reference rays suffice for reading
the layer. The numerical bound used to install the charts is
available before the calculation of the ranks at the two centres.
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

local instance realizedGeometrySpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance realizedGeometryDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance realizedGeometryArena : Arena.Facts := Arena.Facts.holds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open PassiveWindows ProductDisks

namespace PhysicalLayer

variable {u} {S : MarkedWires.Shape} {width δ Bc : ℝ} {R₀ t₀ N l₀ : ℕ}
  (y : PhysicalLayer u N l₀)
  {σ : ℕ → ℝ} (frame : JointPlan.Frame S (2 * f.π.a) d)

/-- Lifts and displays on a retained schedule, before choosing the
ordinary products and rays. The room bound uses one radius for both
registers. -/
structure Displays (width : ℝ) (σ : ℕ → ℝ) : Prop where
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

variable {y frame}
  {L : frame.LayerDistances (ThermalSamples.input u y.V y.free) y.g width r.window.lambda₀ σ t₀}
  {C : ℝ}

/-- Keep the points and profiles of the marked layer, with the probes
now read against the supplied products and rays. -/
theorem Displays.measured (g : y.Displays frame width σ)
    (hp : L.ProductCaps) (hr : L.RayBounds C)
    (h : y.g.Readings (Register.retained u r.round) r.window.toBand S (2 * f.π.a) d R₀ t₀
      width r.window.lambda₀ σ) :
    L.OnPhysical (Register.retained u r.round).k (Register.retained u r.round).depth
      r.window.toBand R₀ := by
  obtain ⟨M, hM, hd, hc, ha⟩ := g.ranges
  have hb := L.rough_of_caps r.window.positive g.fits (Register.square u r.round) hp hr
  exact h.prescribed L hM hd hc ha g.arc g.active g.fits
    (L.probes_of_fits r.window.positive g.fits (Register.square u r.round) g.arc ⟨_, hb⟩)

/-- With any one admissible Hodge record, the bound depends only on
the original format, width, margin and time. In particular it does
not depend on the constant in the speed estimate. -/
theorem Displays.bounded (g : y.Displays frame width σ)
    (hp : L.ProductCaps) (hr : L.RayBounds C)
    (h : y.g.Readings (Register.retained u r.round) r.window.toBand S (2 * f.π.a) d R₀ t₀
      width r.window.lambda₀ σ) (H : Ranks.Hodge (2 * f.π.a) d R₀) :
    ∀ᶠ i in y.L.toFilter, ∀ a j,
      L.distance i a j ^ 2 ≤ JointPlan.Frame.distanceCap S width r.window.lambda₀ t₀ ^ 2 := by
  let w := Register.retained u r.round
  have hb := L.rough_of_caps r.window.positive g.fits (Register.square u r.round) hp hr
  exact (g.measured hp hr h).bounded H r.window.positive g.fits (Register.square u r.round)
    w.increasing w.grows ⟨_, hb⟩

/-- The full geometry uses the centre calculation for the same
displays. No existence theorem for a different choice of products
or rays is needed. -/
theorem Displays.geometry (g : y.Displays frame width σ)
    (hp : L.ProductCaps) (hr : L.RayBounds C)
    (hc : L.HasCentres (Register.retained u r.round).k (Register.retained u r.round).depth
      r.window.toBand R₀) :
    y.Geometry frame L R₀ := by
  have hb := L.rough_of_caps r.window.positive g.fits (Register.square u r.round) hp hr
  exact ⟨g.fits, g.loss, g.ranges, g.arc, g.active, ⟨_, hb⟩,
    L.probes_of_fits r.window.positive g.fits (Register.square u r.round) g.arc ⟨_, hb⟩, hc⟩

/-- The realization used at a selected exponent pair, from the
ordinary cap and speed estimates and the actual native comparison. -/
theorem Displays.realized (g : y.Displays frame width σ)
    (hp : L.ProductCaps) (hr : L.RayBounds C)
    (hc : L.HasCentres (Register.retained u r.round).k (Register.retained u r.round).depth
      r.window.toBand R₀)
    (hl : ∀ᶠ i in y.L.toFilter, ∀ᶠ m in atTop, (u.result (i + 2)).success m →
      NativeReplica place (retained u i).reports (thin u i) (result u i) m
        (frame.presentation (Register.schedule u r.round).scale width r.window.lambda₀)
        (Register.schedule u r.round).scale t₀ frame.law frame.good L.distance
        i (δ / 100) Bc z) :
    y.Realized S width R₀ t₀ δ Bc σ :=
  ⟨frame, L, g.geometry hp hr hc, hl⟩

end PhysicalLayer
end
end SectionConjecture.LogBound.CatalogueLevels
