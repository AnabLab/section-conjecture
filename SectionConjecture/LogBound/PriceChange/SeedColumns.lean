import SectionConjecture.LogBound.PriceChange.Columns
import SectionConjecture.LogBound.PriceChange.Scalar

/-!
# Columns of a sampled seed with arbitrary coefficient field

Trwindow 135–161 and 209–221. The complex slice and the stationary
number-field gates use the same sample phases throughout.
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
open scoped Alphabet

local instance seedSky : InterpolationSystem := recovery.sky

open scoped Grid
attribute [local instance] mask_full Sampling.full

variable [OriginalSpaceLaws] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}

variable {M : ℕ → Reg ℕ} {s : Seeds I M w ε}
    (p : SamplingData (a := a) s e) (v : WindowCalendar w k e)
    {r n : ℕ} {b : (fest I M).Cast} (hb : b.n = r + 3) (φ : Phases n)
    (z : UnitAddTorus (Fin n))

local notation "mark" => SamplingData.sample p v r b hb φ

variable {m m' : Menu} (hm : s.d.meal.menu = m) (hm' : s.d'.meal.menu = m')
    (hr : LeafGates.Rates ((fest I M).K b.n) a.c.pod s.ℓ s.σ (s.g b.n))
    (hv : GateModulus a.c s.ℓ s.σ s.g)
    (hr' : LeafGates.Rates ((fest I s.M').K b.n) a.c.pod s.ℓ' s.σ' (s.g' b.n))
    (D : s.Disk b) (f : Factors ((p.sample v r b hb φ).chart D))

local notation "chart₀" => Seeds.Realized.chart (mark) D
local notation "θ₀" => (fun u => angles φ.u φ.j (z, u))
local notation "θ₁" => angles φ.u' φ.j' (z, φ.θ)
local notation "K₁" => RecoveryOrders.K (fest I s.M') b.n

/-- Collect the actual moving preparation. The coefficients of the
slice may be complex. The single-sample comparisons need only the
rates and modulus of the chosen gates. -/
def seedSource (i : Slot (layout m)) : LeafColumns.Source a.c.pod
    ((fest I M).table b.n (s.Y × s.d.W) s.d.pile) :=
  LeafColumns.moving (c := a.c) (L := s.K) (g := s.g) hr hv
    (atSlot s.d.meal (same s.d.meal hm) i)

local notation "src₀" => seedSource (a := a) (s := s) (b := b) hm hr hv

/-- Exact moving endpoint on the very tray used to price the gates. -/
theorem seed_bends
    (hf : f.x = LeafColumns.array (c := chart₀) (src₀) θ₀ z (tree (layout m)) f.t) :
    (chart₀).s.bends f.t f.x = (chart₀).A z := by
  have ht : Continuous θ₀ :=
    (continuous_angles φ.u φ.j φ.shift).comp (continuous_const.prodMk continuous_id)
  let S := LeafColumns.samples (c := chart₀) (src₀) θ₀ z (tree (layout m)) f ht hf
  refine f.bends_eq_of_array z (S.exact_array fun u => ?_)
  refine (congrArg (tree (layout m)).value ?_).trans
    (LeafPlacement.target (mark) (same s.d.meal hm) z u)
  funext i
  unfold LeafColumns.phase
  rw [LeafColumns.column_place]
  rfl

/-- Assemble the pre-gate points and the two sampled operands on the
actual chart. The right-hand page uses the single private angle. -/
def seedColumns {R : Type} {q : ℕ}
    (hf : f.x = LeafColumns.array (c := chart₀) (src₀) θ₀ z (tree (layout m)) f.t)
    (ha : f.a = scalarPoint p v hb φ z f.q)
    (y : R → Cell a.c.pod.W ((mark).v.X.post ◇ (mark).v.Y.post))
    (Z Q H : ThermalReg a.c.pod.W.thermalScale)
    (o : Z ◇ H ⇝ f.q.reg.post)
    (ho : run o (cellO a.c.pod.W Z ⊠ cellO a.c.pod.W H) = cellO a.c.pod.W f.q.reg.post)
    (hd : f.t.reg.post = ampR ((mark).v.X.post ◇ Z ◇ (mark).v.Y.post) q ◇ Q) :
    Columns f z m m' R q where
  src := src₀
  θ := θ₀
  sampled := hf
  g i := scalarGate hr' θ₁ (atSlot s.d'.meal (same s.d'.meal hm') i)
  a i := (before K₁ a.c.pod.C (atSlot s.d'.meal (same s.d'.meal hm') i)).toCell
  scalar := scalar_columns p v hb φ z D f ha hr' hm'
  y := y
  M := Z
  Q := Q
  H := H
  e := o
  origin := ho
  copies := hd

end
end SectionConjecture.LogBound.PriceChange
