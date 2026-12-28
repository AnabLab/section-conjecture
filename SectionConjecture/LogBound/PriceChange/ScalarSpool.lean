import SectionConjecture.LogBound.PriceChange.Scalar
import SectionConjecture.LogBound.LeafLinks.ColdCost

/-!
# The actual scalar input on an enlarged spool

Trcal 153–189 and 449–495. Approximate only the split endpoint
on the old scalar tray. The scalar preparation is exact at every
phase and remains exact when adding the Taylor modes.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts Schanuel.ThermalPrice
open PriceBounds FinitePanels BoundaryCosts.Physical
open SurfaceEnergy.JetCost JointPlan Flags ProductDisks
open Pitch.Stock PassiveWindows SourceReference
open scoped Alphabet Grid

local instance : InterpolationSystem := recovery.sky

variable [OriginalSpaceLaws] {k ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {M : ℕ → Reg ℕ} {s : Seeds I M w ε}
    (p : SamplingData (a := a) s e) (v : WindowCalendar w k e)
    {r n : ℕ} {b : (fest I M).Cast} (hb : b.n = r + 3) (φ : Phases n)
    (D : s.Disk b)

local notation "mark" => SamplingData.sample p v r b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) D

/-- Choose a common tray for the split approximation and the entire
family of scalar points, keeping the old reference slots. -/
theorem exists_scalar_spool (W : SourceReference chart₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ o : ScalarInputs W δ, (∀ z, o.scalar z = scalarPoint p v hb φ z o.q) ∧
      dist (chart₀).split ((chart₀).v.place o.q o.split) < δ := by
  obtain ⟨q, hq, y, hy⟩ := approximate (s := (chart₀).v) (Z := fun _ : Unit => (chart₀).Y)
    (fun _ => (chart₀).split) W.q hδ
  have hs := (dist_comm _ _).trans_lt (hy ()).1
  refine ⟨⟨q, hq, fun z => scalarPoint p v hb φ z q, y (), ?_, hs.le⟩, fun _ => rfl, hs⟩
  exact fun z => (dist_eq_zero.mpr (scalar_place p v hb φ z q)).le.trans hδ.le

/-- The new tray slots remain at the origin for every sampled phase.
This is the scalar premise of `scalar_columns` on the enlarged spool. -/
theorem spool_scalar {W : SourceReference chart₀} {δ : ℝ} (o : ScalarInputs W δ)
    (ho : ∀ z, o.scalar z = scalarPoint p v hb φ z o.q)
    {t : (chart₀).s.Tray} {q : (chart₀).v.Tray} (ht : W.t ≤ t) (hq : o.q ≤ q)
    (z : UnitAddTorus (Fin n))
    (x : Hall (chart₀).F.C ((chart₀).w.Belt (chart₀).F ◇ (chart₀).X ◇ t.reg)) :
    (spool o ht hq z x).a = scalarPoint p v hb φ z q := by
  change thru hq (o.scalar z) = _
  rw [ho z]
  exact LeafLinks.thru_origin hq _

/-- The resulting factors have the prescribed sampled inputs and
extend both old centres. The moving array may depend on the phase. -/
theorem spool_factors {W : SourceReference chart₀} {δ : ℝ} (o : ScalarInputs W δ)
    (ho : ∀ z, o.scalar z = scalarPoint p v hb φ z o.q)
    {t : (chart₀).s.Tray} {q : (chart₀).v.Tray} (ht : W.t ≤ t) (hq : o.q ≤ q)
    (z : UnitAddTorus (Fin n))
    (x : Hall (chart₀).F.C ((chart₀).w.Belt (chart₀).F ◇ (chart₀).X ◇ t.reg)) :
    spool o ht hq z x =
      ⟨t, q, x, thru ht W.y, scalarPoint p v hb φ z q, thru hq o.split⟩ :=
  congrArg (fun y => (⟨t, q, x, thru ht W.y, y, thru hq o.split⟩ : Factors chart₀))
    (spool_scalar p v hb φ D o ho ht hq z x)

end
end SectionConjecture.LogBound.PriceChange
