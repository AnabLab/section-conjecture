import SectionConjecture.LogBound.PriceChange.ResetArithmetic

/-!
# The reset panel at arithmetic replica height

Trchoice 371–425 and trmean 23–35. Transport the assigned digits
and terminal units in the given order. The moving changes are
specified on the original alphabet and so do not need transport.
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

local instance resetReplicaBanksSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance resetReplicaBanksRecentering : GlobalRecentering := GlobalRecentering.holds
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

open CostedLists PriceRows MarkedCatalogue Puiseux FullRows OperandSheets Groups

variable (s : Installation v i r n N X β ξ)
    {Y K : Type} [Fintype Y] [Field K] [NumberField K] {o : ℕ}

variable (input : ∀ j, s.ResetDigits j)
variable (d₁ : ChartRoute v i Y K o)
variable (l : ℕ) (u : s.Terminal Y K l)

variable {N' : ℕ} (perm : Fin N' ≃ Fin N) (last : GrowthBudget K d₁.p)

local notation "pairs" => MarkedArray.pairAt v i
local notation "moving₀" => (fun j => Paired.moving (pairs j))
local notation "scalar₀" => (fun j => Paired.scalar (pairs j))

open LeafGates ArchOutput

set_option maxHeartbeats 400000 in
/-- Compare against an already numbered arithmetic array. The two
projections refer to the original marking and the original window. -/
def ResetReplicaBanks : Prop :=
  letI : ∀ b, NeZero ((a.priceBoard s.cal r).board.m b) := (a.priceBoard s.cal r).board.wide
  ∀ {P : ℕ} [NeZero P] {M' : Reg ℕ}
    (D : ∀ j, DigitLayout (((pairs j).moving).page η (r + 3)) M'
      (scalarPage (pairs j).scalar (r + 3)) (pairSites k s.m₀ s.m₁) (fun z => (s.u z).map (k * ·)))
    (hw : ∀ j, (((pairs j).moving.page η (r + 3)).prod
      (M'.prod (scalarPage (pairs j).scalar (r + 3)))).Dyadic)
    (u' : ∀ j, Air Y K (M' (τ l) × scalarPage (pairs j).scalar (r + 3) (τ l)))
    (order : Fin N' ≃ Fin (count Γ m i) × Fin P),
    s.H.toReg = M' → (a.priceBoard s.cal r).board.P = P →
    HEq (fun j => (input j).digits) D → HEq u u' →
    (∀ f, (s.order (perm f)).1 = (order f).1) →
    (∀ f, (s.order (perm f)).2.val = (order f).2.val) →
    (s.resetBanks input d₁ l u perm last).reprice (s.cutbackPrice d₁ l last) =
      arithmeticResetBanks η moving₀ scalar₀ (r + 3) M' P (a.priceBoard s.cal r).board.m s.hm s.hm'
        (scaled_pair_fits s.p.fit s.positive) (.leaf s.pick) s.p.q s.p.hc s.p.K s.p.hz
        D hw (τ l) d₁.q d₁.χ d₁.φ u' d₁.S last d₁.slot d₁.wind d₁.shift order (fun j => (input j).ρ)

set_option maxHeartbeats 400000 in
/-- The original chart bank with its reduced price is the bank
computed from the preassigned layouts, for every cast at this height. -/
theorem reset_replica_banks : s.ResetReplicaBanks input d₁ l u perm last := by
  let : ∀ b, NeZero ((a.priceBoard s.cal r).board.m b) := (a.priceBoard s.cal r).board.wide
  intro P hP M' D hw u' order hM hp hD hu h₁ h₂
  refine (s.reprice_resetBanks input d₁ l u perm last).trans ?_
  exact arithmeticResetBanks_eq η moving₀ scalar₀ s.b.n s.H.toReg (a.priceBoard s.cal r).board.P
    (a.priceBoard s.cal r).board.m s.hm s.hm'
    (scaled_pair_fits s.p.fit s.positive) (.leaf s.pick) s.p.q s.p.hc s.p.K s.p.hz
    (fun j => (input j).digits) (fun j => (s.resetPanel input j).charts.warm.dyadic)
    (τ l) d₁.q d₁.χ d₁.φ u d₁.S last d₁.slot d₁.wind d₁.shift (perm.trans s.order)
    (fun j => (input j).ρ) D hw u' order s.hb hM hp hD hu h₁ h₂

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
