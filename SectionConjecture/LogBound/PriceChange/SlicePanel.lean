import SectionConjecture.LogBound.PriceChange.SeedLimits
import SectionConjecture.LogBound.PriceChange.SeedCharts
import SectionConjecture.LogBound.PriceChange.InstalledTrays
import SectionConjecture.LogBound.PriceChange.IssuedCost
import SectionConjecture.LogBound.SeedEstimates.SliceSturdy

/-!
# The issued pair on the moving slice

Trcal 153–189, trwindow 209–221, trmean 53–88. Preserve the
calibrated scalar gates and the actual arrays of the moving slice.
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

local instance paidPanelSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical


/-- The sampled arrays, digit charts and their five signal estimates
on one marking. All fields refer to the actual two preparations.
The last gate accounts for the displacement of the two scalar points. -/
structure Panel {w : Regime} {k : ℝ} {P n : ℕ} [NeZero P]
    (c : ProductDisks.Chart w k P n) (z : UnitAddTorus (Fin n))
    {R : Type} {m m' : Menu} {t C ζ : ℝ} {u : R → List ℝ}
    (fit : Fits (Sum.elim (pairSites k m m') u) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ) (r : ℕ)
    (hs : 0 < signal k r) (ε D endpoint : ℝ) where
  f : Factors c
  j : Columns f z m m' R q
  charts : j.Charts fit F hc K hz
  bounds : charts.OnScale r

  T : Bool → j.register ⇝ j.register
  W : SourceReference c
  ht : W.t ≤ f.t
  hy : f.y = thru ht W.y
  target : dist c.target (c.s.place W.t W.y) ≤ ε / 128 * signal k r
  split : dist c.split (c.v.place f.q f.b) ≤ ε / 32 * signal k r
  cost : |(charts.issue hs T idG).geometric f.b - W.reading| ≤
    ε / 32 * signal k r + endpoint + ε / 128 * signal k r
  reading : |W.reading - D * signal k r| ≤ ε / 32 * signal k r

/-- Displacement of the scalar pair after inserting the transport mode. -/
def displacement {w : Regime} {k : ℝ} {P n r : ℕ} {c : ProductDisks.Chart w k P n}
    {ε V : ℝ} (a : Installed c r ε V) (M : Safe c.F.C.mood)
    (g : M.post ◇ c.Y.post ⇝ M.post ◇ c.Y.post) : ℝ :=
  dist (run g (basePt M.post ⊠ a.z.cell)) (basePt M.post ⊠ a.y.cell)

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
    (fit : Fits (Sum.elim (pairSites k m m') u) t) (F : SignalTerms.Tree R)
    (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    {R₀ : Roof qbar Set.univ} (d : ThermalSamples.Companion R₀ a)

local notation "p₀" => ArchSlice.Paired.sampling v he inner
local notation "mark" => SamplingData.sample (p₀) cal r b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) D
local notation "movingJob" => job v.moving.ℓ v.move.gates v.moving.prep v.moving.q J v.moving.t
local notation "scalarJob" => job v.scalar.ℓ v.scalar.gates v.scalar.prep v.scalar.q J v.scalar.t

set_option maxHeartbeats 400000 in
/-- Compile one marking from the sampled gates. The reference need
only be displayed by the chosen tree. The last gate on the moving
side acts on the mode and the scalar register. -/
def slicePanel
    (hs : 0 < signal k r) {ξ V : ℝ} (a₀ : Installed (chart₀) r ξ V)
    (W : SourceReference (chart₀))
    {t₀ : (chart₀).s.Tray} {q₀ : (chart₀).v.Tray}
    {h : (chart₀).join.tray t₀ q₀ ≤ (chart₀).join.tray W.t W.q}
    (href : W.w = thru h (a₀.padded t₀ q₀))
    (hx : dist (chart₀).target ((chart₀).s.place W.t W.y) ≤ ξ / 128 * signal k r)
    (hy : dist ((table (chart₀).F.C (chart₀).c.l).base (chart₀).v.I a₀.y)
      ((chart₀).v.place W.q W.b) ≤ ξ / 128 * signal k r)
    (hw' : |W.reading - V * signal k r| ≤ ξ / 32 * signal k r)
    (y : R → Hall a.c.pod.C ((chart₀).X ◇ (chart₀).Y))
    (hY : ∀ l, Displays (y l) (u l))
    (hval : F.value (fun l => (y l).toCell) = a₀.ref.toCell)
    (M : Safe a.c.pod.C.mood)
    (ho : (chart₀).c.l.Radius.ok M) (hw : M.post.Warm) (hm₀ : M.post.HasRate 0)
    (g : M.post ◇ (chart₀).Y.post ⇝ M.post ◇ (chart₀).Y.post)
    (l : TransportTrays W (ξ / 32 * signal k r) M q)
    (ha : ∀ z, l.s.scalar z = scalarPoint (p₀) cal hb φ z l.s.q)
    {N E : ℕ} (hD : ((movingJob) b.n).Form k b.n N) (hE : ((scalarJob) b.n).Form k b.n E)
    (hC : rateConstant k t (N + E) = C) (hK : gateAllowance m + gateAllowance m' ≤ K) :
    Panel (chart₀) z fit F q hc K hz r hs ξ V
      (displacement a₀ M g) := by
  let hr := v.rates b.n
  let hv := v.gateModulus
  let hr' := scalar_rates v.scalar v.fixed b.n
  let x := (seedTrays (p₀) cal hb φ hm hr hv D l.centres).x z
  let f := SourceReference.spool l.s l.ht l.hq z x
  have ha' := spool_scalar (p₀) cal hb φ D l.s ha l.ht l.hq z x
  let j := seedColumns (p₀) cal hb φ z hm hm' hr hv hr' D f rfl ha'
    (fun i => (y i).toCell) M.post W.t.reg.post l.s.q.reg.post l.o l.origin l.hd
  let A : j.Charts fit F hc K hz := seedCharts (p₀) cal hb φ z hm hm' hr hv hr' D f
    fit F hc K hz d (η' := v.η') rfl rfl ha' y hY M hw W.t.reg.post l.s.q.reg.post
    l.o l.origin l.hd
  let L : Bool → j.register ⇝ j.register := fun b => if b then idG else (idG ⨷ g) ⨷ idG
  refine ⟨f, j, A, ?_, L, W, l.ht, rfl, hx, l.split_bound, ?_, hw'⟩
  · exact seed_onScale (p₀) cal hb φ z hm hm' hr hv hr' D f j A rfl rfl ha'
      (fun _ => rfl) M rfl ho hw hm₀ (η' := v.η') rfl d.step hD hE hC hK
      (v.moving_sturdy b.n) (v.scalar_sturdy b.n)
  · exact A.issue_cost hs L idG rfl l.fixed g a₀ hy href hval rfl (id_seq idG)


end
end SectionConjecture.LogBound.PriceChange
