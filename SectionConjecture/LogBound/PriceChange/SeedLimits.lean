import SectionConjecture.LogBound.PriceChange.SeedRate
import SectionConjecture.LogBound.PriceChange.SeedGate
import SectionConjecture.LogBound.PriceChange.Group

/-!
# The five estimates at the chosen replica

Trwindow 209–221 and trmean 53–88. The shared design only uses
the menu allowances and bounds for the two formats.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open SeedEstimates PriceBounds FinitePanels BoundaryCosts.Physical
open SurfaceEnergy.JetCost JointPlan Flags ProductDisks LeafPlacement LeafTemplates
open ArchProducts LeafLinks PeriodBounds.ExactCosts Arith
open scoped Alphabet

attribute [local instance] seedSky WindowErrors.Arch.nonzero

open scoped Grid
attribute [local instance] mask_full Sampling.full

variable [OriginalSpaceLaws] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}

variable {s : Seeds I (melodies k η) w ε}
    (p : SamplingData (a := a) s e) (v : WindowCalendar w k e)
    {r n : ℕ} {b : (fest I (melodies k η)).Cast} (hb : b.n = r + 3) (φ : Phases n)
    (z : UnitAddTorus (Fin n))

local notation "mark" => SamplingData.sample p v r b hb φ

variable {m m' : Menu} (hm : s.d.meal.menu = m) (hm' : s.d'.meal.menu = m')
    (hr : LeafGates.Rates ((fest I (melodies k η)).K b.n) a.c.pod s.ℓ s.σ (s.g b.n))
    (hv : GateModulus a.c s.ℓ s.σ s.g)
    (hr' : LeafGates.Rates ((fest I s.M').K b.n) a.c.pod s.ℓ' s.σ' (s.g' b.n))
    (D : s.Disk b) (f : Factors ((p.sample v r b hb φ).chart D))

local notation "chart₀" => Seeds.Realized.chart (mark) D
local notation "θ₀" => (fun u => angles φ.u φ.j (z, u))
local notation "θ₁" => angles φ.u' φ.j' (z, φ.θ)
local notation "K₁" => RecoveryOrders.K (fest I s.M') b.n

local notation "src₀" => seedSource (a := a) (s := s) (b := b) hm hr hv

local notation "src₁" => atSlot s.d'.meal (same s.d'.meal hm')
local notation "movingJob" => job s.ℓ s.g s.d s.q s.J s.t
local notation "scalarJob" => job s.ℓ' s.g' s.d' s.q' s.J' s.t'

variable {R : Type} {q : ℕ} {t C K ζ : ℝ} {u : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') u) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {hz : 0 < ζ}

set_option maxHeartbeats 400000 in
/-- Both format estimates and the bounds for the two families of
shots are needed at this cast alone. The final gates and the centres
of the two approximations do not enter any of the five estimates. -/
theorem seed_onScale (j : Columns f z m m' R q) (A : j.Charts fit F hc K hz)
    (hs : j.src = src₀) (hθ : j.θ = θ₀) (ha : f.a = scalarPoint p v hb φ z f.q)
    (hg : ∀ l, j.g l = scalarGate hr' θ₁ ((src₁) l))
    (M : Safe a.c.pod.C.mood) (hj : j.M = M.post)
    (ho : (chart₀).c.l.Radius.ok M) (hw : M.post.Warm) (hm₀ : M.post.HasRate 0)
    {η' : ℝ} (hη : s.M' b.n = melodies k η' b.n)
    (step : a.c.pod.b.step = a.c.pod.b.eps)
    {N E : ℕ} (hD : ((movingJob) b.n).Form k b.n N) (hE : ((scalarJob) b.n).Form k b.n E)
    (hC : rateConstant k t (N + E) = C)
    (hK : gateAllowance m + gateAllowance m' ≤ K)
    (h : ∀ i, ∀ᶠ l in a.c.pod.b.U,
      s.ℓ.Sturdy s.σ (a.c.pod.b.t l) (uMac k b.n) (s.g b.n i l))
    (h' : ∀ i, ∀ᶠ l in a.c.pod.b.U,
      s.ℓ'.Sturdy s.σ' (a.c.pod.b.t l) (uMac k b.n) (s.g' b.n i l)) :
    A.OnScale r := by
  refine ⟨?_, ?_, ?_, ?_, scalar_cost p v hb φ z D f ha⟩
  · exact congrArg (signal k) hb
  · have hX := (melodies_transport_register p v hb φ D η' hη step hD hE t q
      M ho hw hm₀).2.1
    rw [Columns.X, hj, ← hC]
    exact hX
  · apply A.letters_within (signal_pos (one_lt_two.trans_le a.c.large) r).le hK
    · rw [hs]
      exact seed_moving_phase (s := s) (a := a) (b := b) (hb := hb) (hm := hm)
        (hr := hr) (hv := hv) h
    · intro i
      rw [hg]
      exact seed_scalar_within (s := s) (a := a) (b := b) (hb := hb) (hm' := hm')
        (hr' := hr') h' θ₁ i
  · have hx := j.sampled
    rw [hs, hθ] at hx
    exact seed_bends p v hb φ z hm hr hv D f hx


end
end SectionConjecture.LogBound.PriceChange
