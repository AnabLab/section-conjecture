import SectionConjecture.LogBound.PriceChange.GateRate
import SectionConjecture.LogBound.PriceChange.PairedTerms
import SectionConjecture.LogBound.PriceChange.Scalar

/-!
# The gate bound with interposed transport modes

Trcal 449–478 and trmean 53–60. The extra modes are passive when
reading the scalar leaf. Tensoring its matrices with the identity
preserves both operator norm bounds, so the gate allowance is still
the one determined by the two menus.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation Circuit Window VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Construction BoundaryCosts Schanuel.ThermalPrice
open SeedEstimates LeafLinks LeafGates LeafPlacement LeafTemplates
open PriceBounds BoundaryCosts.Physical
open SurfaceEnergy.JetCost ProductDisks PassiveWindows
open ArchDecay (Within)
open scoped Alphabet Matrix.Norms.L2Operator Kronecker Grid

local instance transportGateSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

/-- Passive registers on the left need no dimension or rate bound. -/
theorem interposed_within {ι : Type} {W : Env ι} {Y : ThermalReg W.thermalScale}
    (M : ThermalReg W.thermalScale) {N : Y ⇝ Y} {a : ℝ} (h : Within N a) :
    Within ((idG : M ⇝ M) ⨷ N) a := by
  have key (i : ι) (A : Matrix (Y i) (Y i) ℂ) :
      ‖(1 : Matrix (M i) (M i) ℂ) ⊗ₖ A‖ ≤ ‖A‖ :=
    (Matrix.l2_opNorm_kronecker_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) Matrix.l2_opNorm_one_le)
  exact ⟨fun ε hε => (h.1 ε hε).mono fun i hi => (key i (N.mat i)).trans hi,
    fun ε hε => (h.2 ε hε).mono fun i hi => (key i (N.back i)).trans hi⟩

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}

variable (v : Paired a I w η J ε e) (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    {r n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = r + 3)
    (φ : Phases n) (disk : (v.seed he inner).Disk b)
    {m m' : Menu} (hm : v.moving.prep.meal.menu = m) (hm' : v.scalar.prep.meal.menu = m')
    (hr : Rates ((fest I (melodies k v.η')).K b.n) a.c.pod v.scalar.ℓ v.scalar.place
      (v.scalar.gates b.n))
    (θ : Circle → Spin) (z : UnitAddTorus (Fin n)) (t : Spin)

local notation "mark" => SamplingData.sample (Paired.sampling v he inner) cal r b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) disk
local notation "src₀" => calibratedSource v he inner b (same v.moving.prep.meal hm)
local notation "src₁" => atSlot v.scalar.prep.meal (same v.scalar.prep.meal hm')

variable (M : ThermalReg a.c.pod.W.thermalScale)

local notation "rightG" => fun j => (idG : M ⇝ M) ⨷ scalarGate hr t ((src₁) j)

variable {R : Type} {u : R → List ℝ} {τ₀ C K ζ : ℝ}
    (hf : Fits (Sum.elim (pairSites k m m') u) τ₀)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (hz : 0 < ζ)

local notation "plan" => pairDesign hf F q hc K hz

/-- The full physical comparison with an arbitrary transport register
between the original moving and scalar pages. -/
theorem transport_within (hK : gateAllowance m + gateAllowance m' ≤ K)
    (D : ∀ l, Fin ((plan).g l) → ThermalReg a.c.pod.W.thermalScale)
    (cf : ∀ l j i, GHZ.Config (D l j i))
    (π : ∀ l i, ((chart₀).X.post ◇ M ◇ (chart₀).Y.post) i ≃ ∀ j, D l j i) :
    ∀ i, Within (W := a.c.pod.W)
      (physicalCopies (c := chart₀) (plan)
        (pairedGates (c := chart₀) (m := m) (m' := m') src₀ θ (rightG) z) D cf π i)
      (signal k r * K) :=
  paired_copies_within (c := chart₀) (plan) (Y := M ◇ (chart₀).Y.post)
    (fun l => LeafLinks.sampled (chart₀) ((src₀) l.1) θ z) (fun l => (rightG) l.2)
    D cf π (signal_pos (one_lt_two.trans_le a.c.large) r).le hK
    (add_nonneg (gateAllowance_nonneg m) (gateAllowance_nonneg m'))
    (fun l => moving_within v he inner cal hb φ disk hm θ z l.1)
    (fun l => interposed_within M (scalar_within v hb hm' hr t l.2))

end
end SectionConjecture.LogBound.PriceChange
