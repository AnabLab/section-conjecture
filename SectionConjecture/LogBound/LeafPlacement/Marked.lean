import SectionConjecture.LogBound.BoundaryCosts.PhysicalCalibration
import SectionConjecture.LogBound.LeafPlacement.Target
import SectionConjecture.LogBound.LeafPlacement.Transport

/-!
# Sampling the same leaf at the installed angles

Proof-NativePanel §4 and the column comparison of #2098. Use the
actual stock and base map of the sampled chart at calendar index
plus three. Agreement with the collected motion gives the same
error at every angle.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafPlacement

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

/-- The physical motion for a single occurrence. All its factors use
the translation, private root and winding chosen on this marking. -/
def actual (i : Slot W) (u : Circle) : Mov (mark).v.X (mark).v.X :=
  motion ((fest I M).K b.n) (page (mark) z u) (atSlot s.d.meal h i)

/-- Choose a common tray before varying the angle. The original
reference is retained on any further enlargement. -/
theorem representatives (t₀ : (mark).v.s.Tray) (he : 0 < ε) (hs : 0 < signal k b.n) :
    ∃ t : (mark).v.s.Tray, t₀ ≤ t ∧
      ∃ x : Slot W → Hall (mark).v.F.C ((mark).v.X ◇ t.reg),
      ∀ (q : (mark).v.s.Tray) (l : t ≤ q) i,
        dist ((mark).v.s.place q (thru l (x i))) (start (mark) h i) ≤ ε / 32 * signal k b.n :=
  choose (start (mark) h) t₀ he hs

/-- Transport through the physical gate on this tray. The ideal
inputs and outputs use the base inclusion of the sampled chart. -/
theorem exact_error {t : (mark).v.s.Tray} {i : Slot W} {u : Circle}
    {g : (mark).v.X ◇ t.reg ⇝ (mark).v.X ◇ t.reg}
    (hg : Agrees t g (actual p v hb φ h z i u))
    (x : Hall (mark).v.F.C ((mark).v.X ◇ t.reg)) :
    dist ((mark).v.s.place t (run g x)) (ideal (mark) h z i u) =
      dist ((mark).v.s.place t x) (start (mark) h i) :=
  carry hg x (before ((fest I M).K b.n) a.c.fuel.C (atSlot s.d.meal h i))

end
end SectionConjecture.LogBound.LeafPlacement
