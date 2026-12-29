import SectionConjecture.LogBound.LeafGates.Storage

/-!
# Agreement on the sampling tray

Trmean 37–109. Undo the storage permutation in the column
comparison. The same proof works when the sampled unit has been
rewritten in a different set of variables and the evaluations
have already been identified.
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

omit [Digit] [OriginalSpaceLaws] in
private theorem unrel {X Y : Type} (e : X ≃ Y) (A : Matrix X X ℂ) :
    (reindex e e A).submatrix e e = A := by
  ext i j
  simp

/-- The evaluation field of the sampled leaf gives the matrix
comparison for carrying its placement error at every angle. -/
theorem agreement (hr : Rates ((fest I M).K b.n) a.c.pod s.ℓ s.σ (s.g b.n))
    (t : (mark).v.s.Tray) {Y : (mark).v.ι → Type} [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (Y i)] (rel : ∀ i, ((mark).v.X ◇ t.reg) i ≃ Y i) (l : Slot W)
    (g : Circle → (mark).v.X ◇ t.reg ⇝ (mark).v.X ◇ t.reg)
    (hg : ∀ᶠ i in (mark).v.F.b.U, ∀ u : Circle,
      (g u).mat i = ((port p v hb φ z u).evalM (store p v hb φ h t rel l i).val).submatrix
        (rel i) (rel i)) (u : Circle) :
    Agrees t (g u) (actual p v hb φ h z l u) := by
  filter_upwards [hg, stored p v hb φ h z hr t rel l] with i hi hi'
  rw [hi u, (hi' u).mat, unrel]

end
end SectionConjecture.LogBound.LeafGates
