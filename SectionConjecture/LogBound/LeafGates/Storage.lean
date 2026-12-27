import SectionConjecture.LogBound.LeafPlacement.Columns
import SectionConjecture.LogBound.LeafGates.Cloud

/-!
# The stored moving units on a sampled tray

Trmean 37–109, trmark 119–145. Store each shot of the issued seed
in the original coefficient field. Use the private angle of the
marking for the whole leaf and leave the spare slots untouched.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafGates

noncomputable section

open Filter Topology OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts
open HodgeBounds
open scoped Alphabet

local instance : InterpolationSystem := recovery.sky
open LeafPlacement Groups Matrix
open scoped Kronecker
open BoundaryCosts.Physical PriceBounds Schanuel.ThermalPrice FinitePanels

variable [Digit] [OriginalSpaceLaws] {k ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {M : ℕ → Reg ℕ}
    {s : Seeds I M w ε} {n r : ℕ} (p : SamplingData (a := a) s e)
    (v : WindowCalendar w k e) {b : (fest I M).Cast} (hb : b.n = r + 3) (φ : Phases n)
    {W : Rope Unit Unit} (h : layout s.d.meal = W) (z : UnitAddTorus (Fin n))

local notation "mark" => SamplingData.sample p v r b hb φ

/-- The one port of the sampled leaf, determined by the marked root. -/
def port (u : Circle) : Port Bool s.K .arch :=
  s.ℓ.port s.σ (angles (mark).u (mark).j (z, u))

/-- A single-sample unit including the identity on the tray and the
change of coordinates to the storage register. -/
def store (t : (mark).v.s.Tray) {Y : (mark).v.ι → Type} [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (Y i)] (rel : ∀ i, ((mark).v.X ◇ t.reg) i ≃ Y i) (l : Slot W)
    (i : (mark).v.ι) : Air Bool s.K (Y i) :=
  glReindex (rel i) (glTens
    (collect ((fest I M).K b.n) i (fun j => s.g b.n j i) (atSlot s.d.meal h l),
      (1 : Air Bool s.K (t.reg i))))

/-- The stored matrix and inverse on all selected pages, uniformly
in the angle and with identical page indices at all shots. -/
theorem stored (hr : Rates ((fest I M).K b.n) a.c.pod s.ℓ s.σ (s.g b.n))
    (t : (mark).v.s.Tray) {Y : (mark).v.ι → Type} [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (Y i)] (rel : ∀ i, ((mark).v.X ◇ t.reg) i ≃ Y i) (l : Slot W) :
    ∀ᶠ i in (mark).v.F.b.U, ∀ u : Circle, Reads (port p v hb φ z u)
      (store p v hb φ h t rel l i)
      (reindex (rel i) (rel i) ((actual p v hb φ h z l u).mat i ⊗ₖ 1))
      (reindex (rel i) (rel i) ((actual p v hb φ h z l u).back i ⊗ₖ 1)) := by
  filter_upwards [collect_reads hr (atSlot s.d.meal h l)] with i hi u
  have h₀ := Reads.pad (X := (mark).v.X i) (hi (angles (mark).u (mark).j (z, u))) (t.reg i)
  exact Reads.relabel (X := ((mark).v.X ◇ t.reg) i) h₀ (rel i)

end
end SectionConjecture.LogBound.LeafGates
