import SectionConjecture.LogBound.PriceChange.InstalledTerms
import SectionConjecture.LogBound.OperandLetters.FibreTable

/-!
# The invoice of the installed signed programs

Proof-PrescribedRows §§3–5 and trchoice 351–360. Compare at a raw
index of the actual cell. The installed order and the issued length
determine its window count, before any repetition over copies.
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

local instance invoiceSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance invoiceRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] [Nonempty Γ] {m : Request h d → Test → ℕ+}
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

open OperandLetters PriceRows

variable (s : Installation v i r n N X β ξ)
    {Y : Type} [Fintype Y] (F : FibreTable h d Y)
    (delay : ℕ → ℕ) {k₀ : ℝ} (hk : 1 < k₀) (scale : k₀ = k)
    (b : ℕ) (y : Y)
    (hd : s.design = (F.five i.1 y).reading i.2)
    {N' : ℕ} (perm : Fin N' ≃ Fin N) (hn : 0 < N')
    (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r)

local notation "table₀" => F.terms delay hk
local notation "src₀" => Subtype.val (s.source perm hn he)

include scale hd in
/-- The full ordered pair of terms at the raw index, including the
alphabet and the strike scale, before taking either signed order. -/
theorem fibre_pair :
    (table₀).pair b r i.1 y i.2 = ⟨(src₀).α, (src₀).u, (src₀).v⟩ := by
  subst k₀
  exact s.source_pair F.prescription delay hk b y hd perm hn he

include scale hd in
/-- On a successful cell use the lengths at any stable index.
The prescribed receiver instructions and the installed source
have the same price in both orders. -/
theorem fibre_invoice {W : ℕ}
    (marks : ((table₀).marks r i.1 y : ℕ) = count Γ m i)
    (length : ((table₀).marks r i.1 y : ℕ) * W = N') :
    let ρ := PeriodBounds.signal k r
    let f := ((F.five i.1 y).reading i.2).pair.term ρ false
    let g := ((F.five i.1 y).reading i.2).pair.term ρ true
    let q := ((((table₀).rows b r i.1 y i.2 : ℕ) * W : ℕ) : ℝ)
    W = s.group.P ∧
    Output.Family.weight f g s.group.P = Output.Family.weight (src₀).u (src₀).v s.group.P ∧
    q = Output.Family.weight f g s.group.P ∧
    q = Output.Family.weight g f s.group.P ∧
    q = Output.Family.weight (src₀).v (src₀).u s.group.P := by
  have windows : W = s.group.P := by
    apply Nat.mul_left_cancel ((table₀).marks r i.1 y).pos
    refine length.trans ?_
    rw [marks]
    have hcard := Fintype.card_congr (perm.trans s.order)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hcard
    exact hcard
  have recv := (table₀).weight b r i.1 y i.2 s.group.P
  subst k₀
  subst W
  have send := s.source_weight F.prescription delay hk b y hd perm hn he s.group.P
  exact ⟨rfl, recv.1.symm.trans send.1, recv.1, recv.2, send.2⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
