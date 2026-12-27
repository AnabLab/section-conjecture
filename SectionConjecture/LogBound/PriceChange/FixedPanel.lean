import SectionConjecture.LogBound.PriceChange.SlicePanel
import SectionConjecture.LogBound.PriceChange.FixedPlacement
import SectionConjecture.LogBound.PriceChange.DigitRead

/-!
# A panel with prescribed arithmetic digits

Trcal 153–189 and trwindow 209–221. The approximation trays are
chosen here. The digit registers and all reference positions
already come with the arithmetic layout.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance preassignedSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice SeedEstimates PriceBounds PeriodBounds.ExactCosts Arith
open scoped Grid

attribute [local instance] mask_full Sampling.full

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B₀ : Type} [Fintype B₀] {ι : B₀ → Type} [∀ j, Finite (ι j)]
    {H : ℝ} {M₀ : ℕ} (v : ArchSlice.Paired a ι I w η J ε e H M₀)
    (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    {r n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = r + 3) (φ : Phases n)
    (z : UnitAddTorus (Fin n)) (D : (v.seed he inner).Disk b)
    {m m' : Menu} (hm : v.moving.prep.meal.menu = m) (hm' : v.scalar.prep.meal.menu = m')
    {R : Type} {u : R → List ℝ} {t C ζ : ℝ}
    (fit : Fits (Sum.elim (pairSites k m m') u) t)
    (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    {R₀ : Roof qbar Set.univ} (d : ThermalSamples.Companion R₀ a)
    (hs : 0 < signal k r)

local notation "p₀" => ArchSlice.Paired.sampling v he inner
local notation "mark" => SamplingData.sample (p₀) cal r b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) D
local notation "movingJob" => job v.moving.ℓ v.move.gates v.moving.prep v.moving.q J v.moving.t
local notation "scalarJob" => job v.scalar.ℓ v.scalar.gates v.scalar.prep v.scalar.q J v.scalar.t

local notation "move₀" => fun i => before (RecoveryOrders.K (fest I (melodies k η)) b.n) a.c.pod.C
  (atSlot v.moving.prep.meal (same v.moving.prep.meal hm) i)
local notation "scalar₀" => fun i => before (RecoveryOrders.K (fest I (melodies k v.η')) b.n) a.c.pod.C
  (atSlot v.scalar.prep.meal (same v.scalar.prep.meal hm') i)

/-- Fixed arithmetic layout and its point equations on one marking. -/
structure PanelDigits (u : R → List ℝ) (pick : R) (M : Safe a.c.pod.C.mood)
    {ξ V : ℝ} (a₀ : Installed (chart₀) r ξ V) where
  digits : DigitLayout (chart₀).X.toReg M.toReg (chart₀).Y.toReg (pairSites k m m') u
  points : digits.Matches (C := a.c.pod.C) (move₀) (scalar₀) pick a₀.ref

local notation "board" M:max => Safe.post (ProductDisks.Chart.X chart₀) ◇ Safe.post M ◇
  Safe.post (ProductDisks.Chart.Y chart₀)
local notation "copies" M:max => (board M) ◇ ampR (board M) q

set_option maxHeartbeats 400000 in
/-- Keep the actual point slots and reference digits. The final reference
permutation changes just the marking and acts trivially on all copies. -/
def fixedReferencePanel {ξ V : ℝ} (hξ : 0 < ξ) (a₀ : Installed (chart₀) r ξ V)
    (pick : R) (M : Safe a.c.pod.C.mood)
    (digits : DigitLayout (chart₀).X.toReg M.toReg (chart₀).Y.toReg (pairSites k m m') u)
    (points : digits.Matches (C := a.c.pod.C) (move₀) (scalar₀) pick (digits.y pick a.c.pod.C))
    (R₁ : (board M) ⇝ (board M)) (R₂ : (copies M) ⇝ (copies M)) (hr₂ : R₂ = R₁ ⨷ idG)
    (send : run R₁ (interpose (W := (chart₀).F.W) (X := (chart₀).X.post) (Y := (chart₀).Y.post)
      M.post (digits.y pick a.c.pod.C).toCell) = interpose (W := (chart₀).F.W)
      (X := (chart₀).X.post) (Y := (chart₀).Y.post) M.post a₀.ref.toCell)
    (ho : (chart₀).c.l.Radius.ok M) (hw : M.post.Warm) (hm₀ : M.post.HasRate 0)
    (g : M.post ◇ (chart₀).Y.post ⇝ M.post ◇ (chart₀).Y.post)
    {N E : ℕ} (hD : ((movingJob) b.n).Form k b.n N) (hE : ((scalarJob) b.n).Form k b.n E)
    (hC : rateConstant k t (N + E) = C) (hK : gateAllowance m + gateAllowance m' ≤ K) :
    Panel (chart₀) z fit (.leaf pick) q hc K hz r hs ξ V (displacement a₀ M g) := by
  let ref := a₀.reference default default hξ hs
  let W := ref.choose
  have hw₀ := ref.choose_spec
  have hδ : 0 < ξ / 32 * signal k r := by positivity
  let trays := exists_transport_trays v he inner cal hb φ D W hδ M ho q
  let l := trays.choose
  have ha := trays.choose_spec
  let hr := v.rates b.n
  let hv := v.gateModulus
  let hr' := scalar_rates v.scalar v.fixed b.n
  let x := (seedTrays (p₀) cal hb φ hm hr hv D l.centres).x z
  let f := SourceReference.spool l.s l.ht l.hq z x
  have ha' := spool_scalar (p₀) cal hb φ D l.s ha l.ht l.hq z x
  let j := seedColumns (p₀) cal hb φ z hm hm' hr hv hr' D f rfl ha'
    (fun i => (digits.y i a.c.pod.C).toCell) M.post W.t.reg.post l.s.q.reg.post
    l.o l.origin l.hd
  have hscalar := seed_scalar_warm_at (p₀) cal hb φ D (η := v.η') rfl
  have warm : j.X.Warm :=
    (sample_warm (p₀) cal r b hb φ D).pair (hw.pair hscalar)
  let A : j.Charts fit (.leaf pick) hc K hz := j.fixedCharts fit (.leaf pick) hc K hz
    digits.digits (inferInstance : Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)).out
    d.laws.out d.ghz d.step d.agree warm points.columns
  let L : Bool → j.register ⇝ j.register := fun b => if b then R₂ else (idG ⨷ g) ⨷ idG
  refine ⟨f, j, A, ?_, L, W, l.ht, rfl, hw₀.2.1, l.split_bound, ?_, hw₀.2.2.2⟩
  · exact seed_onScale (p₀) cal hb φ z hm hm' hr hv hr' D f j A rfl rfl ha'
      (fun _ => rfl) M rfl ho hw hm₀ (η' := v.η') rfl d.step hD hE hC hK
      (v.moving_sturdy b.n) (v.scalar_sturdy b.n)
  · exact A.issue_reference hs L idG rfl l.fixed g a₀ hw₀.2.2.1 hw₀.1.2.2.choose_spec
      R₁ send rfl ((seq_id R₂).trans hr₂)

set_option maxHeartbeats 400000 in
/-- Compile the panel at the sample, keeping the same layout on
the actual and the unused reference leaves. -/
def fixedPanel {ξ V : ℝ} (hξ : 0 < ξ) (a₀ : Installed (chart₀) r ξ V)
    (pick : R) (M : Safe a.c.pod.C.mood)
    (digits : DigitLayout (chart₀).X.toReg M.toReg (chart₀).Y.toReg (pairSites k m m') u)
    (points : digits.Matches (C := a.c.pod.C) (move₀) (scalar₀) pick a₀.ref)
    (ho : (chart₀).c.l.Radius.ok M) (hw : M.post.Warm) (hm₀ : M.post.HasRate 0)
    (g : M.post ◇ (chart₀).Y.post ⇝ M.post ◇ (chart₀).Y.post)
    {N E : ℕ} (hD : ((movingJob) b.n).Form k b.n N) (hE : ((scalarJob) b.n).Form k b.n E)
    (hC : rateConstant k t (N + E) = C) (hK : gateAllowance m + gateAllowance m' ≤ K) :
    Panel (chart₀) z fit (.leaf pick) q hc K hz r hs ξ V (displacement a₀ M g) := by
  refine fixedReferencePanel v he inner cal hb φ z D hm hm' fit q hc K hz d hs hξ a₀ pick M
    digits ⟨rfl, points.2⟩ idG idG (by rw [par_id_id]) ?_ ho hw hm₀ g hD hE hC hK
  rw [run_id, points.1]
  rfl

end
end SectionConjecture.LogBound.PriceChange
