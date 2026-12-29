import SectionConjecture.LogBound.PriceChange.MovingBudget
import SectionConjecture.LogBound.PriceChange.ScalarBudget
import SectionConjecture.LogBound.PriceChange.PairedUnits

/-!
# Issuing the arithmetic units of a sampled pair

Trwindow 209–221 and trmean 190–222. Use the full algebraic moving
gates and the private scalar gates in precisely the slots of the
sampled preparations. The scalar transport modes are idle until
the terminal action. Payment and evaluation concern the same units.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical

local instance bankUnitsSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace PriceChange.Columns.Charts.Units

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}
    {j : Columns p z m m' R q} {t C ζ : ℝ} {r : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}
    {v : Charts j fit F hc K hz} {S : ℝ} {hS : 0 < S} {i : c.ι}
    {J L : Type} [Fintype J] [Field L] [NumberField L]

/-- The terminal unit acts only on the transport modes and the scalar register. -/
abbrev TerminalUnit (j : Columns p z m m' R q) (i : c.ι) (J L : Type)
    [Field L] := Air J L ((j.M ◇ c.Y.post) i)

local notation "DFT₀" => (dftGate (fun i => P * c.w.m i) ⨷ idG :
  beltP P c.w.m ◇ j.X ⇝ beltP P c.w.m ◇ j.X)
local notation "U₀" => (fun l => invG DFT₀ ⨟ j.motion l ⨟ DFT₀)

/-- The two gate comparisons used to read a physical window. -/
abbrev ReadAt (a : Units v hS i J L) (p₀ : Port J L .arch)
    (G : j.M ◇ c.Y.post ⇝ j.M ◇ c.Y.post) : Prop :=
  (∀ l, AbsoluteGate p₀.σ p₀.z (a.moving l) ∧
    (invG assocG ⨟ (U₀ l ⨷ idG) ⨟ assocG : beltP P c.w.m ◇ j.register ⇝ _).mat i =
      (p₀.evalM (a.moving l).val).submatrix (v.leg hS i) (v.leg hS i)) ∧
  ∀ b : Bool, LastAt (W := c.F.W) (X := j.register) (k := i) (n := P * c.w.m i)
    p₀ (v.leg hS i) (if b then idG else (idG ⨷ G) ⨷ idG) (a.last b)

end PriceChange.Columns.Charts.Units

namespace SeedEstimates.ArchSlice.Paired

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

variable [OriginalSpaceLaws] {k η T ε e H : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {price : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ price} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {M : ℕ} (v : ArchSlice.Paired a ι I w η T ε e H M)

variable [Arena.Facts]
    (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    (cal : WindowCalendar w k e) {r d : ℕ} {b : (fest I (melodies k η)).Cast}
    (hb : b.n = r + 3) (φ : Phases d) (D : (v.seed he inner).Disk b)

local notation "mark" => SamplingData.sample (v.sampling he inner) cal r b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) D

variable {m m' : Menu} (hm : v.moving.prep.meal.menu = m) (hm' : v.scalar.prep.meal.menu = m')

variable {f : FinitePanels.Factors (((v.sampling he inner).sample cal r b hb φ).chart D)}
    {z : UnitAddTorus (Fin d)} {R : Type} {q : ℕ} {j : PriceChange.Columns f z m m' R q}
    {t C ζ : ℝ} {u₀ : R → List ℝ}
    {fit : LeafTemplates.Fits (Sum.elim (pairSites k m m') u₀) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}

variable (A : j.Charts fit F hc K hz) {S : ℝ} (hS : 0 < S)
    (i : (((v.sampling he inner).sample cal r b hb φ).chart D).ι)
    {J L : Type} [Fintype J] [Field L] [NumberField L]
    (ψ : v.moving.Variables ↪ J) (ξ : Bool ↪ J) (ι₀ : L →+* qbar)

variable (u : Columns.Charts.Units.TerminalUnit j i J L)

local notation "slot₀" => atSlot v.moving.prep.meal (same v.moving.prep.meal hm)
local notation "slot₁" => atSlot v.scalar.prep.meal (same v.scalar.prep.meal hm')
local notation "g₀" => (fun l => v.fullUnit v.moving.wireEmbedding b.n i (slot₀ l))
local notation "g₁" => (fun l => collect (counter k (melodies k v.η') b.n) i
  (fun j => v.scalar.gates b.n j i) (slot₁ l))

set_option maxHeartbeats 400000 in
/-- Descend the paired units in the order of the sampled physical chart. -/
abbrev bankUnits : Columns.Charts.Units A hS i J L :=
  Columns.Charts.pairedUnits A hS i (Equiv.refl (j.M i)) (I := v.moving.Variables)
    (.inl true) (.inl false) (RingHom.id qbar) v.scalar.φ ψ ξ ι₀ g₀ g₁ u

local notation "bank₀" => bankUnits v he inner cal hb φ D hm hm' A hS i ψ ξ ι₀ u

variable {ord : J → ℕ+} (heψ : ord ∘ ψ = v.moving.commonOrders)
    (heξ : ord ∘ ξ = v.scalar.ℓ.e)
    (cover : ↑v.moving.routeTest ⊆ Set.range ι₀)
    (inputs : ∀ j, (v.moving.r j).InputsOver ι₀)
    (cover' : ↑v.scalar.o.2.1 ⊆ Set.range ι₀)

include heψ heξ cover inputs cover'

set_option maxHeartbeats 400000 in
/-- The merged leaf allowance and the terminal allowance pay every
window, for the same field and the same sampled day. -/
theorem bankUnits_paid {s : GrowthBudget L ord}
    (hle : ((v.movingBudget ι₀ b.n i).rename ψ ord).merge
      ((v.scalarBudget ι₀ b.n i).rename ξ ord) ≤ s)
    (hu : s.Carries u) (pp : Fin (a.priceBoard cal r).board.P) :
    ((bank₀).row pp).Paid s :=
  Columns.Charts.pairedUnits_paid A hS i (Equiv.refl (j.M i)) (I := v.moving.Variables)
    (.inl true) (.inl false) (RingHom.id qbar) v.scalar.φ ψ ξ ι₀ g₀ g₁ u
    (s := v.movingBudget ι₀ b.n i) (s' := v.scalarBudget ι₀ b.n i)
    heψ (heξ.trans v.scalar_orders)
    (v.moving_stored ι₀ b.n i cover inputs hm) (v.scalar_stored ι₀ b.n i cover' hm')
    hle hu pp

local notation "x₀" => v.moving.commonPort (j.θ (ProductDisks.Chart.angles (chart₀) z i))
local notation "x₁" => v.scalar.ℓ.port v.scalar.place (BoundaryCosts.angles φ.u' φ.j' (z, φ.θ))

set_option maxHeartbeats 400000 in
/-- Evaluate both actions at the restricted issued ports. The leaf
comparisons are the two readings of this marking on the retained day. -/
theorem bankUnits_eval (p₀ : Port J L .arch) (σ : qbar →+* ℂ)
    (ports : p₀.σ = σ.comp ι₀ ∧
      x₀ = ⟨σ.comp (RingHom.id qbar), p₀.z ∘ ψ⟩ ∧
      x₁ = ⟨σ.comp v.scalar.φ, p₀.z ∘ ξ⟩)
    (reads :
      let c := (chart₀)
      letI : Fintype (c.Y.post i) := c.Y.post.toFrame.fintype i
      letI : DecidableEq (c.Y.post i) := c.Y.post.toFrame.decidableEq i
      (∀ l, ReadsBelt chart₀ (j.src l) j.θ z i (.inl true) (.inl false) x₀ (g₀ l)) ∧
      (∀ l, LeafGates.Reads (X := c.Y.post i) x₁ (g₁ l)
        ((j.g l).mat i) ((j.g l).back i)))
    (G : j.M ◇ (chart₀).Y.post ⇝ j.M ◇ (chart₀).Y.post)
    (hu : AbsoluteGate p₀.σ p₀.z u) (hG : G.mat i = p₀.evalM u.val) :
    (bank₀).ReadAt p₀ G :=
  Columns.Charts.pairedUnits_eval A hS i (Equiv.refl (j.M i)) (I := v.moving.Variables)
    (.inl true) (.inl false) (RingHom.id qbar) v.scalar.φ ψ ξ ι₀ g₀ g₁ u
    (s := v.movingBudget ι₀ b.n i) (s' := v.scalarBudget ι₀ b.n i)
    heψ (heξ.trans v.scalar_orders)
    (v.moving_stored ι₀ b.n i cover inputs hm) (v.scalar_stored ι₀ b.n i cover' hm')
    p₀ σ (by intro h; cases h) ports.1 ports.2.1 ports.2.2
    reads.1 reads.2 G hu hG

end SeedEstimates.ArchSlice.Paired

end
end SectionConjecture.LogBound
