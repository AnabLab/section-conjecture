import SectionConjecture.LogBound.PriceChange.ArrayGroup

/-!
# A common digit list for the marked references

Trcal 153–189 and trmean 53–88. The paid references of one
request use a common form and two common ancillary forms.
Each list describes the actual joint cast at that marking.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open PassiveWindows Schanuel.Pairing
open scoped Alphabet

local instance arrayReferenceSky : InterpolationSystem := recovery.sky

open LeafTemplates BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Arena ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

local instance referenceRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] [Nonempty Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    (v : MarkedArray a ι w η J α e G M entry)
    (ha : 0 < α)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    (i : Request h d × Test)

open Plant.Readings (count)
open OAI.AlgebraicGeometry.ZilberPink.Grid (ScaleCap)

variable {r n : ℕ} (cal : WindowCalendar w k (e i.1 i.2))
    {b : (fest a.c.fuel.ink (melodies k η)).Cast} (hb : b.n = r + 3)
    (φ : Fin (count Γ m i) → Phases n)
    (D : ∀ j, ((v.pairAt i j).seed ha inner).Disk b)
    {N : ℕ} (order : Fin N ≃ Fin (count Γ m i) × Fin (a.priceBoard cal r).board.P)

variable {X : Γ → ℝ} {ξ : ℝ}
    (A : ∀ j, Installed ((v.arrayGroup ha inner i cal hb φ D order).v j)
      r ξ (X (Plant.Readings.entry Γ m i j).1))
    {left right : ResidueForm}
    (hl : ∀ j, (v.pairAt i j).moving.prep.anc.form = left)
    (hr : ∀ j, (v.pairAt i j).scalar.prep.anc.form = right)

include hl hr

/-- All the references of the cast display the same list at scale `k`.
Only the expression of the test enters the installed reference. -/
theorem arrayReference {ray : ResidueForm} {V : Fin (count Γ m i) → ℝ}
    (test : ∀ j, CentreTest ((v.pairAt i j).seed ha inner) ξ (V j))
    (hform : ∀ j, (test j).expr.form = ray)
    (href : ∀ j, let s := (v.pairAt i j).seed ha inner
      (A j).ref = JointCast.warm (fest a.c.fuel.ink (melodies k η))
        (fest a.c.fuel.ink s.M') s.d s.d' b.n (test j).expr) :
    ∀ j u, Displays (A j).ref ((jointWidths ray left right u).map (k * ·)) := by
  intro j u
  let s := (v.pairAt i j).seed ha inner
  rw [href j, ← hform j, ← hl j, ← hr j, ← jointWidths_scale]
  exact joint_display (fest a.c.fuel.ink (melodies k η))
    (fest a.c.fuel.ink s.M') s.d s.d' b.n (test j).expr

/-- For actual links the shared shift is the one on the marked array.
The warm reference can vary with the marking, even on a fixed lift. -/
theorem arrayLinkReference {depth time : ℕ}
    {Y : Fin (count Γ m i) → Type} [∀ j, PeriodBounds.Alphabet (Y j)]
    [∀ j, AddCommGroup (Y j)] {x z : ∀ j, a.c.fuel.A (Y j)}
    (link : ∀ j, Link ((v.pairAt i j).seed ha inner) (x j) ξ)
    (ray : ∀ j, ProbeReadings.AtDepth depth time (z j))
    (href : ∀ j, let s := (v.pairAt i j).seed ha inner
      (A j).ref = JointCast.warm (fest a.c.fuel.ink (melodies k η))
        (fest a.c.fuel.ink s.M') s.d s.d' b.n ((link j).test (ray j)).expr) :
    ∀ j u, Displays (A j).ref
      ((jointWidths (FlagMetric.RayCharts.form J (time * ScaleCap.width) depth)
        left right u).map (k * ·)) := by
  refine arrayReference v ha inner i cal hb φ D order A hl hr
    (ray := .perm (FlagMetric.RayCharts.form J (time * ScaleCap.width) depth))
    (fun j => (link j).test (ray j)) ?_ href
  exact fun j => link_reference_form (link j) (ray j)

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray
