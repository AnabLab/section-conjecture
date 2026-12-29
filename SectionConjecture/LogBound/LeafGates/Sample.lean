import SectionConjecture.LogBound.LeafGates.Calibration
import SectionConjecture.LogBound.LeafGates.Agreement

/-!
# The moving comparison on a calibrated pair

Pojoin 19–37, trcal 114–189, trmean 37–109. Consume the sampled
tree and the port evaluations on the actual marked board. The only
metric input for each moving slot is the pre-gate approximation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafGates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky

open SeedEstimates

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} (v : Paired a I w η J ε e)
    (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))

open PriceBounds FinitePanels BoundaryCosts.Physical LeafPlacement
open SurfaceEnergy.JetCost JointPlan Flags ProductDisks

variable {r n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = r + 3)
    (φ : Phases n) {W : Rope Unit Unit} (h : layout v.moving.prep.meal = W)
    (z : UnitAddTorus (Fin n))

local notation "mark" => SamplingData.sample (Paired.sampling v he inner) cal r b hb φ
local notation "info" => Paired.sampling v he inner

/-- The three moving inputs of `Installed.template_costs` obtained
on one marking. `hg` is the evaluation of the point letters in the
sampled tree. All reference letters are allowed. -/
theorem calibrated {R : Type} (D : (v.seed he inner).Disk b)
    (q : Factors ((mark).chart D)) {Y : (mark).v.ι → Type} [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (Y i)] (rel : ∀ i, ((mark).v.X ◇ q.t.reg) i ≃ Y i)
    (f : Slot W ⊕ R → Circle → (mark).v.s.P (mark).v.X)
    (samples : q.TreeSamples z (left W R) f)
    (x : Slot W → Hall (mark).v.F.C ((mark).v.X ◇ q.t.reg))
    (g : Slot W → Circle → (mark).v.X ◇ q.t.reg ⇝ (mark).v.X ◇ q.t.reg)
    (hf : ∀ l u, f (.inl l) u = (mark).v.s.place q.t (run (g l u) (x l)))
    (hg : ∀ l, ∀ᶠ i in (mark).v.F.b.U, ∀ u : Circle,
      (g l u).mat i = ((port (info) cal hb φ z u).evalM
        (store (info) cal hb φ h q.t rel l i).val).submatrix (rel i) (rel i))
    (hx : ∀ l, dist ((mark).v.s.place q.t (x l)) (start (mark) h l) ≤ ε / 32 * signal k b.n)
    (hs : 0 < signal k b.n) :
    ∃ f₀ : Slot W ⊕ R → Circle → (mark).v.s.P (mark).v.X,
      Nonempty (q.TreeSamples z (left W R) f) ∧
      (∀ u, (left W R).value (fun l => f₀ l u) = ((mark).chart D).f z u) ∧
      ∀ l u, dist (f l u) (f₀ l u) ≤ ε / 32 * signal k b.n :=
  columns (info) cal hb φ h z D q f samples x g hf
    (fun l => agreement (info) cal hb φ h z (rates v he inner b.n) q.t rel l (g l) (hg l))
    hx he hs

end
end SectionConjecture.LogBound.LeafGates
