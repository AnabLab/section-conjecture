import SectionConjecture.LogBound.PriceChange.ChartEval
import SectionConjecture.LogBound.ArchOutput.IssuedWindow

/-!
# The physical slots of an issued chart

Trsync 35–49 and trwindow 209–221. Read the two cusp roots and the
start of the board at private slots. The scalar auxiliary and all
passive arguments retain their ordinary readings. The row may reuse
any one of these arguments across wires or markings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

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

local instance chartSlotSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance chartSlotRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    {v : MarkedArray a ι w η J α e G M entry} {i : Request h d × Test}
    {r n N : ℕ} {X : Γ → ℝ} {β ξ : ℝ}

open Plant.Readings (count count_pos)
open WindowErrors Volume OperandTests
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

open CostedLists PriceRows MarkedCatalogue Puiseux FullRows OperandSheets Groups

open LeafGates ArchOutput SignedSamples RowLaws InternalSheets

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {Y K : Type} [Field K] [NumberField K] {o : ℕ}

namespace ChartRoute

variable (d₁ : ChartRoute v i Y K (o + n)) (x : UnitAddTorus (Fin o))

/-- A slot and its ordinary reading, before choosing the private point. -/
def OrdinaryAt (u : Y) (θ : Circle) : Prop :=
  ∃ b : Fin o, d₁.slot u = finSumFinEquiv (.inl b) ∧
    d₁.shift u * ((x b).toCircle ^ (d₁.wind u : ℕ)) = θ

/-- A private coordinate with prescribed winding and shift. -/
def PrivateAt (u : Y) (b : Fin n) (w : ℕ+) (θ : Circle) : Prop :=
  d₁.slot u = finSumFinEquiv (.inr b) ∧ d₁.wind u = w ∧ d₁.shift u = θ

variable [Fintype Y] (z : UnitAddTorus (Fin n))

abbrev tint : Y → Circle :=
  (Angles.ofVars d₁.slot d₁.wind d₁.shift).tint (Fintype.equivFin Y).symm (x, z)

theorem tint_apply (u : Y) : d₁.tint x z u =
    d₁.shift u * ((RowLaws.join (x, z) (d₁.slot u)).toCircle ^ (d₁.wind u : ℕ)) := by
  have h := (Angles.ofVars d₁.slot d₁.wind d₁.shift).tint_apply (Fintype.equivFin Y).symm
    (x, z) (Fintype.equivFin Y u)
  simpa [tint, Angles.ofVars] using h

theorem tint_ordinary {u : Y} {θ : Circle} (h : d₁.OrdinaryAt x u θ) :
    d₁.tint x z u = θ := by
  obtain ⟨b, hs, ht⟩ := h
  rw [tint_apply, hs, join_left]
  exact ht

theorem tint_private {u : Y} {b : Fin n} {w : ℕ+} {θ : Circle} (h : d₁.PrivateAt u b w θ) :
    d₁.tint x z u = θ * ((z b).toCircle ^ (w : ℕ)) := by
  rw [tint_apply, h.1, join_right, h.2.1, h.2.2]

abbrev port (σ : qbar →+* ℂ) : Port Y K .arch :=
  Port.tinted (σ.comp d₁.φ) d₁.p d₁.S (d₁.tint x z)

end ChartRoute

variable [Nonempty Γ]

/-- The ordinary point and the private roots chosen for the test.
All equalities here precede the choice of a retained observation. -/
structure AtChartSlots (s : Installation v i r n N X β ξ) (d₁ : ChartRoute v i Y K (o + n))
    (σ : qbar →+* ℂ) (x : UnitAddTorus (Fin o)) : Prop where
  moving : ∀ j, (v.pairAt i j).moving.σ = σ
  scalar : ∀ j, (v.pairAt i j).scalar.place = σ.comp (v.pairAt i j).scalar.φ
  cusp : ∀ j θ, d₁.PrivateAt ((d₁.q j).axis false) ((s.φ j).u.slot (s.φ j).j)
    ((s.φ j).u.wind (s.φ j).j) ((s.φ j).u.shift θ (s.φ j).j)
  rotation : ∀ j t, (s.φ j).τ t = 1
  sample : ∀ j, ∃ b : Fin n, d₁.slot ((d₁.q j).axis true) = finSumFinEquiv (.inr b) ∧
    ∀ z : UnitAddTorus (Fin n), d₁.shift ((d₁.q j).axis true) * ((z b).toCircle ^ (d₁.wind ((d₁.q j).axis true) : ℕ)) =
      (s.φ j).α z
  auxiliary : ∀ j, d₁.OrdinaryAt x (d₁.χ j true) (s.φ j).θ
  scalarCusp : ∀ j, d₁.PrivateAt (d₁.χ j false) ((s.φ j).u'.slot (s.φ j).j')
    ((s.φ j).u'.wind (s.φ j).j') ((s.φ j).u'.shift (s.φ j).θ (s.φ j).j')
  passive : ∀ j t (a : (v.pairAt i j).moving.Passive t),
    d₁.OrdinaryAt x ((d₁.q j).wire t a.val) (((v.pairAt i j).moving.r t).phase a.val)

/-- Read the two private cusp roots and the private starting angle
from the same row. The scalar auxiliary is an ordinary angle. -/
def ChartRoute.phaseAt [Fintype Y] (d₁ : ChartRoute v i Y K (o + n))
    (j : Fin (count Γ m i)) (p : Bool → Fin n) (r' : Fin n) (θ : Circle) : Phases n :=
  let angles := Angles.ofVars (o := o) (d := n) d₁.slot d₁.wind d₁.shift
  let order := Fintype.equivFin Y
  privatePhases angles order.symm (d₁.q j).axis p
    (privateRoot angles (order (d₁.χ j false)) r') 0 θ

/-- When using the route's private roots, the slot assignments suffice.
The winds, shifts and fixed rotation are supplied by the construction. -/
theorem atChartSlots_of_phases [Fintype Y]
    (s : Installation v i r n N X β ξ) (d₁ : ChartRoute v i Y K (o + n))
    (σ : qbar →+* ℂ) (x : UnitAddTorus (Fin o))
    (p : Fin (count Γ m i) → Bool → Fin n) (r' : Fin (count Γ m i) → Fin n)
    (θ : Fin (count Γ m i) → Circle)
    (hφ : ∀ j, s.φ j = d₁.phaseAt j (p j) (r' j) (θ j))
    (hm : ∀ j, (v.pairAt i j).moving.σ = σ)
    (hs : ∀ j, (v.pairAt i j).scalar.place = σ.comp (v.pairAt i j).scalar.φ)
    (ha : ∀ j b, d₁.slot ((d₁.q j).axis b) = finSumFinEquiv (.inr (p j b)))
    (hc : ∀ j, d₁.slot (d₁.χ j false) = finSumFinEquiv (.inr (r' j)))
    (ht : ∀ j, d₁.OrdinaryAt x (d₁.χ j true) (θ j))
    (hp : ∀ j t (u : (v.pairAt i j).moving.Passive t),
      d₁.OrdinaryAt x ((d₁.q j).wire t u.val) (((v.pairAt i j).moving.r t).phase u.val)) :
    s.AtChartSlots d₁ σ x where
  moving := hm
  scalar := hs
  cusp j u := by
    rw [hφ]
    refine ⟨ha j false, ?_, ?_⟩ <;>
      simp [ChartRoute.phaseAt, privatePhases, privateRoot, Angles.ofVars]
  rotation j t := by rw [hφ]; rfl
  sample j := by
    refine ⟨p j true, ha j true, ?_⟩
    intro z
    rw [hφ]
    simp [ChartRoute.phaseAt, privatePhases, Angles.ofVars]
  auxiliary j := by rw [hφ]; exact ht j
  scalarCusp j := by
    rw [hφ]
    refine ⟨hc j, ?_, ?_⟩ <;>
      simp [ChartRoute.phaseAt, privatePhases, privateRoot, Angles.ofVars]
  passive := hp

section ChartPorts

variable (s : Installation v i r n N X β ξ) (d₁ : ChartRoute v i Y K o)

/-- Use the actual arguments of the issued page. It suffices to
compare angles on the two pairs of axes and each individual wire.
No agreement is needed on coordinates unused by that wire. -/
theorem chartPorts_of_angles (l : ℕ) (j : Fin (count Γ m i))
    (p : Port Y K .arch) (σ : qbar →+* ℂ) (y : Y → Circle)
    (hφ : p.σ = σ.comp d₁.φ) (hz : p.z = Puiseux.tint d₁.p d₁.S y)
    (hσ : σ = (v.pairAt i j).moving.σ)
    (hχ : (v.pairAt i j).scalar.place = σ.comp (v.pairAt i j).scalar.φ)
    (ha : ∀ b, y ((d₁.q j).axis b) = BoundaryCosts.angles (s.φ j).u (s.φ j).j
      (s.z, (s.φ j).α s.z * (s.φ j).τ (τ l)) b)
    (ho : ∀ t (x : (v.pairAt i j).moving.Passive t),
      y ((d₁.q j).wire t x.val) = (d₁.q j).phase ((d₁.q j).wire t x.val))
    (hs : y ∘ d₁.χ j = BoundaryCosts.angles (s.φ j).u' (s.φ j).j' (s.z, (s.φ j).θ)) :
    s.ChartPorts d₁ l j p σ := by
  refine ⟨hφ, hσ, ?_, ?_⟩
  · intro t
    rw [hz, d₁.he j, d₁.hd j]
    exact (d₁.q j).read_wire _ y ha (fun u x hx => ho u ⟨x, hx⟩) t
  · rw [hχ, hz]
    apply congrArg (Port.mk (f := .arch) (σ.comp (v.pairAt i j).scalar.φ))
    change Puiseux.tint (v.pairAt i j).scalar.ℓ.e (v.pairAt i j).scalar.ℓ.S _ =
      Puiseux.tint (d₁.p ∘ d₁.χ j) (d₁.S ∘ d₁.χ j) (y ∘ d₁.χ j)
    rw [d₁.he' j, d₁.hd' j, hs]

end ChartPorts

namespace AtChartSlots

variable {s : Installation v i r n N X β ξ} {d₁ : ChartRoute v i Y K (o + n)}
    {σ : qbar →+* ℂ} {x : UnitAddTorus (Fin o)} (hslot : s.AtChartSlots d₁ σ x)

include hslot

theorem fixed (j) (u v' : Circle) : (s.φ j).u.shift u (s.φ j).j = (s.φ j).u.shift v' (s.φ j).j :=
  (hslot.cusp j u).2.2.symm.trans (hslot.cusp j v').2.2

variable [Fintype Y] (j : Fin (count Γ m i))

theorem active (t : ℕ) (b : Bool) : d₁.tint x s.z ((d₁.q j).axis b) =
    BoundaryCosts.angles (s.φ j).u (s.φ j).j (s.z, (s.φ j).α s.z * (s.φ j).τ t) b := by
  cases b
  · exact d₁.tint_private x s.z (hslot.cusp j ((s.φ j).α s.z * (s.φ j).τ t))
  · obtain ⟨b, hs, ha⟩ := hslot.sample j
    rw [BoundaryCosts.angles_true, hslot.rotation j, mul_one, ChartRoute.tint_apply, hs, join_right]
    exact ha s.z

theorem ordinary (t) (u : (v.pairAt i j).moving.Passive t) :
    d₁.tint x s.z ((d₁.q j).wire t u.val) = (d₁.q j).phase ((d₁.q j).wire t u.val) :=
  (d₁.tint_ordinary x s.z (hslot.passive j t u)).trans ((d₁.q j).passive t u.val u.property).symm

theorem branch : d₁.tint x s.z ∘ d₁.χ j =
    BoundaryCosts.angles (s.φ j).u' (s.φ j).j' (s.z, (s.φ j).θ) := by
  funext b
  cases b
  · exact d₁.tint_private x s.z (hslot.scalarCusp j)
  · exact d₁.tint_ordinary x s.z (hslot.auxiliary j)

/-- Both preparations read at this single port, at every retained observation. -/
theorem ports (l : ℕ) : s.ChartPorts d₁ l j (d₁.port x s.z σ) σ :=
  s.chartPorts_of_angles d₁ l j _ σ (d₁.tint x s.z) rfl rfl
    (hslot.moving j).symm (hslot.scalar j) (hslot.active j (τ l))
    (hslot.ordinary j) (hslot.branch j)

end AtChartSlots

section Grid

variable {c : Parameters} [Fintype Y] (s : Installation v i r c.privateDim N X β ξ)
    (d₁ : ChartRoute v i Y K (c.ordinary + c.privateDim))
    {N' : ℕ} (perm : Fin N' ≃ Fin N) {ρ : Type} (l : ℕ) (x : PriceRows.Arch c (τ l) ρ)
    {M₀ δ y : ℝ} {E : Envelope} (u : s.Terminal Y K l) (last : GrowthBudget K d₁.p)
    (paid : (s.chartBanks d₁ l u perm last).Fits a.c.large (τ l) r
      (M₀ + δ / (units a.c.large (τ l) r).R) E)
    (p₀ : ℕ) [Fact p₀.Prime] (hδ : 0 < δ) (C₁ C₂ : ℝ) (hy : |y| ≤ M₀)

set_option maxHeartbeats 400000 in
/-- Rounding and choosing a direction leave the physical port unchanged. -/
theorem chart_issued (dir : Bool) :
    issuedPort (gridRows (c := c) (paid.price false) p₀ hδ C₁ C₂ hy dir) x =
      d₁.port x.1.2.1 x.2 x.1.1.2 := by
  cases dir <;> rfl

set_option maxHeartbeats 400000 in
/-- The restrictions at the actual issued port of the rounded grid row. -/
theorem chart_grid_ports (dir : Bool) (hx : x.2 = s.z)
    (hslot : s.AtChartSlots d₁ x.1.1.2 x.1.2.1) (j : Fin (count Γ m i)) :
    s.ChartPorts d₁ l j
      (issuedPort (gridRows (c := c) (paid.price false) p₀ hδ C₁ C₂ hy dir) x) x.1.1.2 := by
  rw [s.chart_issued d₁ perm l x u last paid p₀ hδ C₁ C₂ hy dir, hx]
  exact hslot.ports j l

end Grid

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
