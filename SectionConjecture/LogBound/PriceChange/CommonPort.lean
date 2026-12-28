import SectionConjecture.LogBound.PriceChange.SliceApplication

/-!
# A common port for the full moving wires

Trcal 60–63 and trwindow 209–221. All shots of one moving preparation
share their sampling variable and cusp root. Each other coordinate is
indexed by the wire that uses it. The orders, depths and passive angles
are fixed before the phase is chosen.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison HodgeBounds HodgeBounds.FourierGates
open scoped Classical

namespace Moving

variable {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {k J ε : ℝ} (v : Moving ι k J ε)

/-- The arguments of a wire outside its two distinguished axes. -/
abbrev Passive (j : B × Fin v.N) :=
  {x : (v.r j).A // x ∉ Set.range (v.r j).axis}

/-- The two common arguments followed by one passive block per wire. -/
abbrev Variables := Bool ⊕ Σ j, v.Passive j

private def splitAxes (j : B × Fin v.N) : Bool ⊕ v.Passive j ≃ (v.r j).A :=
  (Equiv.sumCongr (Equiv.ofInjective (v.r j).axis (v.r j).axis.injective)
    (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range (v.r j).axis))

/-- Use the common slots on the active axes and the indicated block elsewhere. -/
def wireEmbedding (j : B × Fin v.N) : (v.r j).A ↪ v.Variables :=
  (v.splitAxes j).symm.toEmbedding.trans
    ((Function.Embedding.refl Bool).sumMap (Function.Embedding.sigmaMk j))

private theorem wireEmbedding_split (j : B × Fin v.N) (x : Bool ⊕ v.Passive j) :
    v.wireEmbedding j (v.splitAxes j x) = Sum.map id (Sigma.mk j) x := by
  change Sum.map id (Sigma.mk j) ((v.splitAxes j).symm (v.splitAxes j x)) = _
  rw [Equiv.symm_apply_apply]

theorem wireEmbedding_axis (j : B × Fin v.N) (b : Bool) :
    v.wireEmbedding j ((v.r j).axis b) = .inl b :=
  v.wireEmbedding_split j (.inl b)

theorem wireEmbedding_passive (j : B × Fin v.N) (x : v.Passive j) :
    v.wireEmbedding j x.val = .inr ⟨j, x⟩ :=
  v.wireEmbedding_split j (.inr x)

/-- Combine coordinate data agreeing on the two axes. -/
def common {Y : Type} (b : Bool → Y) (y : ∀ j, (v.r j).A → Y) : v.Variables → Y :=
  Sum.elim b fun z => y z.1 z.2.val

theorem common_wire {Y : Type} (b : Bool → Y) (y : ∀ j, (v.r j).A → Y)
    (j : B × Fin v.N) (h : ∀ a, y j ((v.r j).axis a) = b a) :
    v.common b y ∘ v.wireEmbedding j = y j := by
  funext x
  obtain ⟨x, rfl⟩ := (v.splitAxes j).surjective x
  rw [Function.comp_apply, wireEmbedding_split]
  cases x with
  | inl a => exact (h a).symm
  | inr => rfl

def commonOrders := v.common v.ℓ.e fun j => (v.r j).e

def commonDepths := v.common v.ℓ.S fun j => (v.r j).W

def commonPhase (θ : Spin) := v.common θ fun j => (v.r j).phase

theorem commonOrders_wire (j : B × Fin v.N) :
    v.commonOrders ∘ v.wireEmbedding j = (v.r j).e :=
  v.common_wire _ _ j (v.r j).orders

theorem commonDepths_wire (j : B × Fin v.N) :
    v.commonDepths ∘ v.wireEmbedding j = (v.r j).W :=
  v.common_wire _ _ j (v.r j).scale

/-- The palette of the moving arithmetic family at this phase. -/
def commonPort (θ : Spin) : Port v.Variables qbar .arch :=
  Port.tinted v.σ v.commonOrders v.commonDepths (v.commonPhase θ)

theorem commonPort_σ (θ : Spin) : (v.commonPort θ).σ = v.σ := rfl

theorem commonPort_wire (θ : Spin) (j : B × Fin v.N) :
    (v.commonPort θ).z ∘ v.wireEmbedding j = (v.r j).palette θ := by
  funext x
  obtain ⟨x, rfl⟩ := (v.splitAxes j).surjective x
  rw [Function.comp_apply, wireEmbedding_split]
  cases x with
  | inl a => exact ((v.r j).active θ a).symm
  | inr y =>
    have h (a : Bool) : y.val ≠ (v.r j).axis a :=
      fun h' => y.property ⟨a, h'.symm⟩
    change Puiseux.tint (v.r j).e (v.r j).W (v.r j).phase y.val = (v.r j).palette θ y.val
    simp [Wire.palette, Puiseux.tint, h]

theorem card_passive (j : B × Fin v.N) :
    Fintype.card (v.Passive j) = Fintype.card (v.r j).A - 2 := by
  rw [← Fintype.card_congr (v.splitAxes j), Fintype.card_sum, Fintype.card_bool]
  omega

/-- Count the shared arguments even when the family has no shots. -/
theorem card_variables :
    Fintype.card v.Variables = 2 + ∑ j, (Fintype.card (v.r j).A - 2) := by
  change Fintype.card (Bool ⊕ Σ j, v.Passive j) = _
  rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_sigma]
  exact congrArg (2 + ·) (Finset.sum_congr rfl fun j _ => v.card_passive j)

theorem card_variables_le {m : ℕ} (h : ∀ j, Fintype.card (v.r j).A ≤ m) :
    Fintype.card v.Variables ≤ 2 + (Fintype.card B * v.N) * (m - 2) := by
  rw [v.card_variables]
  refine Nat.add_le_add_left ?_ _
  calc
    _ ≤ ∑ _ : B × Fin v.N, (m - 2) :=
      Finset.sum_le_sum fun j _ => Nat.sub_le_sub_right (h j) 2
    _ = _ := by simp [Fintype.card_prod]

end Moving

namespace Paired

open OAI.AlgebraicGeometry.ZilberPink Schanuel
open Presentation CAT Circuit HodgeBounds.DiagramBounds
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open LeafGates Filter PriceChange LeafPlacement LeafTemplates PriceBounds BoundaryCosts.Physical
open scoped Grid Alphabet

local instance commonPortSky : InterpolationSystem := recovery.sky

attribute [local instance] mask_full Sampling.full WindowErrors.Arch.nonzero

variable [OriginalSpaceLaws] {k η T ε t H : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {price : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ price} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {M : ℕ} (v : ArchSlice.Paired a ι I w η T ε t H M)

variable [Arena.Facts]
    (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    (cal : WindowCalendar w k t) {r d₀ : ℕ} {b : (fest I (melodies k η)).Cast}
    (hb : b.n = r + 3) (φ : Phases d₀) (z : UnitAddTorus (Fin d₀))
    {m m' : Menu} (hm : v.moving.prep.meal.menu = m) (hm' : v.scalar.prep.meal.menu = m')
    (hr : Rates ((fest I (melodies k η)).K b.n)
      a.c.pod v.moving.ℓ (RingHom.id ℂ) (v.move.gates b.n))
    (hv : GateModulus a.c v.moving.ℓ (RingHom.id ℂ) v.move.gates)
    (hr' : Rates ((fest I (melodies k v.η')).K b.n)
      a.c.pod v.scalar.ℓ v.scalar.place (v.scalar.gates b.n))
    (D : (v.seed he inner).Disk b)

local notation "info" => ArchSlice.Paired.sampling v he inner
local notation "mark" => SamplingData.sample info cal r b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) D
local notation "θ₀" => (fun u => BoundaryCosts.angles φ.u φ.j (z, u))
local notation "θ₁" => BoundaryCosts.angles φ.u' φ.j' (z, φ.θ)
local notation "src₀" => seedSource (a := a) (s := ArchSlice.Paired.seed v he inner)
  (b := b) hm hr hv
local notation "slot₀" => atSlot v.moving.prep.meal (same v.moving.prep.meal hm)
local notation "slot₁" => atSlot v.scalar.prep.meal (same v.scalar.prep.meal hm')
local notation "g₁" => (fun l i => collect (counter k (melodies k v.η') b.n) i
  (fun j => v.scalar.gates b.n j i) ((slot₁) l))

set_option maxHeartbeats 400000 in
/-- All leaves of both actual preparations on the same pages, with the
moving units over the algebraic numbers at the common moving port. -/
theorem fullUnit_common (fixed : ∀ u v, φ.u.shift u φ.j = φ.u.shift v φ.j) :
    ∀ᶠ i in (chart₀).F.W.U,
      (∀ l, ReadsBelt chart₀ (src₀ l) θ₀ z i (.inl true) (.inl false)
        (v.moving.commonPort (θ₀ ((chart₀).angles z i)))
        (v.fullUnit v.moving.wireEmbedding b.n i (slot₀ l))) ∧
      (∀ l, LeafGates.Reads (X := (chart₀).Y i)
        (v.scalar.ℓ.port v.scalar.place θ₁) (g₁ l i)
        ((scalarGate hr' θ₁ (slot₁ l)).mat i) ((scalarGate hr' θ₁ (slot₁ l)).back i)) := by
  filter_upwards [v.fullUnit_seed he inner cal hb φ z hm hm' hr hv hr' D fixed] with i hi
  exact ⟨hi.1 v.moving.wireEmbedding (v.moving.commonPort (θ₀ ((chart₀).angles z i)))
    (.inl true) (.inl false) rfl (v.moving.commonPort_wire _)
    (fun j => v.moving.wireEmbedding_axis j true), hi.2⟩

end Paired

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
