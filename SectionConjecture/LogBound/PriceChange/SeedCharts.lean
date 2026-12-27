import SectionConjecture.LogBound.PriceChange.SeedColumns
import SectionConjecture.LogBound.PriceChange.TransportInputs
import SectionConjecture.LogBound.PriceChange.Charts
import SectionConjecture.LogBound.PriceChange.System
import SectionConjecture.LogBound.PriceChange.SeedReference

/-!
# Digit charts of the sampled pair

Trwindow 209–221 and trmean 53–88. The same pair of menus
determines the preparation slots and their digit columns.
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

local instance sampledChartsSky : InterpolationSystem := recovery.sky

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

variable {R : Type} {u : R → List ℝ} {t C ζ : ℝ}
    {q : ℕ} (hf : Fits (Sum.elim (pairSites k m m') u) t)
    (F : SignalTerms.Tree R) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    {R₀ : Roof qbar Set.univ} (d : ThermalSamples.Companion R₀ a)

set_option maxHeartbeats 400000 in
/-- Digit charts for the two sampled preparations on the same board
as the enlarged reference points, with arbitrary moving coefficients. -/
def seedCharts {η' : ℝ} (hη : s.M' b.n = melodies k η' b.n)
    (hx : f.x = LeafColumns.array (c := chart₀) (src₀) θ₀ z (tree (layout m)) f.t)
    (ha : f.a = scalarPoint p v hb φ z f.q)
    (y : R → Hall a.c.pod.C ((chart₀).X ◇ (chart₀).Y))
    (hY : ∀ l, Displays (y l) (u l))
    (M : Safe a.c.pod.C.mood) (hM : M.post.Warm)
    (Q H : ThermalReg a.c.pod.W.thermalScale)
    (o : M.post ◇ H ⇝ f.q.reg.post)
    (ho : run o (cellO a.c.pod.W M.post ⊠ cellO a.c.pod.W H) = cellO a.c.pod.W f.q.reg.post)
    (hd : f.t.reg.post = ampR ((mark).v.X.post ◇ M.post ◇ (mark).v.Y.post) q ◇ Q) :
    (seedColumns p v hb φ z hm hm' hr hv hr' D f hx ha
      (fun l => (y l).toCell) M.post Q H o ho hd).Charts hf F hc K hz := by
  have hscalar := seed_scalar_warm_at p v hb φ D hη
  have input := transport_inputs p v hb φ D hm hm' (src₀)
    (fun _ => rfl) hscalar M hM hf F q hc K hz d d.ghz y hY
  have slots := input.choose_spec
  have order := slots.choose_spec
  exact ⟨d.price, d.agree, d.ghz, (sample_warm p v r b hb φ D).pair (hM.pair hscalar),
    input.choose, slots.choose, order.choose, order.choose_spec.1, order.choose_spec.2⟩


end
end SectionConjecture.LogBound.PriceChange
