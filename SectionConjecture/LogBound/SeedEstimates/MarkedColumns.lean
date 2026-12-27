import SectionConjecture.LogBound.LeafGates.MovingLeaves

/-!
# The two readings of a marked shot on the physical board

Trwindow 209–221 and trcal 114–189. At every page of a sampled
column the unit of a moving shot reads the original doubled gate
in both directions, with the same passive angles.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit CAT
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Filter Construction BoundaryCosts Schanuel.ThermalPrice
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky

local instance : GlobalRecentering := GlobalRecentering.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
  {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {h d : ℕ} {Γ : Type} {m : Request h d → Test → ℕ+}

namespace MarkedArray

variable {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
  {e : Request h d → Test → ℝ} {M : Z → ℕ}
  {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
  (v : MarkedArray a ι w η J α e G M entry)
  (ha : 0 < α)
  (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))

open VolumeComparison Seating Arena SeedCompilation Transport
open PriceBounds BoundaryCosts.Physical Schanuel.Window

/-- The raw matrix and its inverse on a rotating column. The rotation
is exactly the one used by `LeafColumns.samples` on the belt at replica
`r + 3`. The forward equality is the one from `marked_matrix`. -/
theorem column_reads (ν : Request h d) (j : Test) (g : Γ) (i : Fin (m ν j))
    (z : B (entry ν j g i) × Fin (v.paired ν j g i).moving.N)
    (cal : WindowCalendar w k (e ν j)) (r : ℕ) {n : ℕ} (φ : Phases n)
    (x : UnitAddTorus (Fin n)) (q : Batch.Index (a.priceBoard cal r).board.all) (t : ℕ) :
    let u := v.paired ν j g i
    let s := (issue v ha inner).seed ν j g i
    let θ := fun i => BoundaryCosts.angles φ.u φ.j (x, φ.α x * φ.τ i * Window.sample (q i))
    let p := u.moving.r z
    let wet := p.wet_of_room (u.move.price.room z)
    let l := TensorBand.span (r + 3)
    let D := TensorBand.tone k η (r + 3) t
    let A := MovingGates.gate u.moving.σ (p.ρ l t) D (p.C * D) (p.shear l t)
      (MovingGates.evalMarkings u.moving.σ (p.palette (θ t)) (wet (θ t)))
    (s.ℓ.play a.c.pod.b s.σ θ _ (s.g (r + 3) z)).mat t = A.val ∧
      LeafGates.Reads (s.ℓ.port s.σ (θ t)) (s.g (r + 3) z t) A.val A.inv := by
  intro u s θ p wet l D A
  let f := u.moving.slices u.move.price u.move.restrict z
  have ho := f.ok (θ t) l t D
  refine ⟨v.marked_matrix ha inner ν j g i z (r + 3) θ t, ho.1.abs, ho.2.abs,
    (f.fwd (θ t) l t D).trans (p.reads wet (θ t) l t D), ?_⟩
  exact (f.rev (θ t) l t D).trans (MovingGates.evalM_gate_inv u.moving.σ
    (p.palette (θ t)) (p.ρ l t) D (p.C * D) (p.shear l t) (wet (θ t)))

end MarkedArray
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
