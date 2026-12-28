import SectionConjecture.LogBound.PriceChange.EntrySlopes
import SectionConjecture.LogBound.PriceChange.CommonPayments
import SectionConjecture.LogBound.CostedLists.PacketRates

/-!
# The ordinary payments from the packet rate table

Trchoice 6–22 and 166–203, trcal 473–475. The finite rate table of the packet
(`CostedLists.PacketRates`, with `Paid` at the physical scale and the chosen growth)
supplies every growth condition of the ordinary test on the issued reset banks:

* the slope of every axis of the common chart (`Depths.rates_axisCharge`), from
  `Paid.pitch` and `Paid.slope`, once the floor of the table is below the pitch floor;
* the terminal charge of the ordinary schedule at most one (`Depths.rates_terminal`),
  from `Paid.copies`, once the pitch ceiling is below the ceiling of the table;
* the mesh, the four extra growth units and the repeated fee of
  `ResetEntry.banks_paid_common` (`ResetEntry.banks_rates_common`), from `Paid.orders` and
  `Paid.copies`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OperandCosts CostedLists

namespace PriceChange.RoleSlots.Depths

variable {Δ : Type} (D : Depths) (rt : PacketRates) {k s g H v C₀ : ℝ}

/-- **Every slope on the pitch schedule from the table.** If the table covers the
normalized slope `(v + 1) / H` and its floor is below the pitch floor, the slope `v` is
paid on every axis of the common chart. -/
theorem rates_axisCharge (paid : rt.Paid k g) (hC₀ : 0 < C₀) (hk : 1 ≤ k) (hs : s ≤ 1)
    (hSs : D.Ss.val = C₀ * k) (hSm : D.Sm.val = C₀ * k) (haux : D.auxiliary.val = C₀ * k)
    (hfloor : rt.floor ≤ D.pitchFloor C₀) (hH : 1 ≤ H) (hv : rt.Covers k ((v + 1) / H))
    (y : Common Δ) : AxisCharge g H (k ^ s) v (D.common k s y) :=
  D.pitch_axisCharge hC₀ hk hs hSs hSm haux
    (paid.pitch.trans (mul_le_mul_of_nonneg_left hfloor (zero_le_one.trans paid.one)))
    (paid.slope hH hv) y

/-- **The terminal charge of the ordinary schedule from the table** (first case of
`TerminalCharge`, with `R₀ = 1`). If the pitch ceiling is below the ceiling of the table
and the table covers `extra * Cr` with `1 ≤ Cr`, the terminal charge at any three axes of
the common chart is at most one. -/
theorem rates_terminal (paid : rt.Paid k g) (hk : 1 ≤ k) (hs : s ≤ 1)
    (hSs : D.Ss.val = C₀ * k) (hSm : D.Sm.val = C₀ * k) (haux : D.auxiliary.val = C₀ * k)
    (hceil : D.pitchCeiling C₀ ≤ rt.ceiling) {Cr : ℝ} {extra : ℕ} (hCr : 1 ≤ Cr)
    (hcov : rt.Covers k ((extra : ℝ) * Cr)) (y₁ y₂ y₃ : Common Δ) :
    60 * (D.common k s y₁ + D.common k s y₂) / k ^ 9 +
      (extra : ℝ) * (60 * (D.common k s y₁ + D.common k s y₃) / k ^ 9) ≤ 1 := by
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  have le (y : Common Δ) : D.common k s y ≤ rt.ceiling * k :=
    (D.pitch_common_le hk hs hSs hSm haux y).trans (mul_le_mul_of_nonneg_right hceil hk₀)
  refine PriceChange.terminal_charge_le (zero_lt_one.trans_le hk) (Nat.cast_nonneg _)
    (le y₁) (le y₂) (le y₃) ?_
  rw [mul_one]
  exact (paid.copies hCr hcov).2.2

end PriceChange.RoleSlots.Depths

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups Arith
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput MovingGates
open HodgeBounds.CompositeHeights (Airy)
open scoped Alphabet Classical BigOperators

local instance ratesCommonSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds TerminalBudget OperandCosts
open scoped Grid

namespace ArchSlice

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

variable {k J α η : ℝ} {n : ℕ} {M : Reg ℕ} {i : ℕ} {m m' : Menu} {R : Type}
    {r : R → List ℝ} {Y L : Type} [Fintype Y] [Field L] [NumberField L]
    {A : Type} [Fintype A] (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {t C ζ : ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (φ : L →+* qbar) {depth : Y → ℕ+} (S : Y → ℝ) {o : ℕ} (slot : Y ↪ Fin o)
    (wind : Y → ℕ+) (shift : Y → Circle) {N : ℕ} (order : Fin N ≃ A × Fin P)
    (x : A → ResetEntry k J α η n M i m m' r Y L)

namespace ResetEntry

local notation "point₀" => (pointCharge φ x : GrowthBudget L depth)
local notation "seed₀" => (seedCharge φ x : GrowthBudget L depth)

variable {κ : ℝ} {m₀ b₀ j₀ : ℕ} (c : Cutoffs κ (Flags.Amplitude.dyadic m₀) b₀ j₀)
    {F' H g C₀ C₁ C₂ Cr : ℝ} {y₀ : Y}

set_option maxHeartbeats 400000 in
/-- **The ordinary test on an issued reset bank, paid by the packet rate table.** The mesh
of the table bounds the logarithms of both ramp depths at the height `H`, and the table
covers the repeated fee `extra * Cr` with `1 ≤ Cr`. Then the growth `g` of `Paid` pays the
mesh with four extra units and the repeated fee, and `banks_paid_common` applies. -/
theorem banks_rates_common [DecidableEq Y] (rt : PacketRates) (paid : rt.Paid κ g)
    (hy : ∀ j, (x j).axes false = y₀) (hp : (point₀).offset ≤ C₁) (hs : (seed₀).offset ≤ C₂)
    (extra : ℕ) (y₁ y₂ : Y) (j R₀ : ℕ) [NeZero R₀]
    (A₀ : Type) [Fintype A₀] (w₀ regular : GrowthBudget L depth) {s' : ℝ}
    (hκ : 2 ≤ κ) (hm : (2 : ℝ) ^ m₀ ≤ κ) (hcount : (Fintype.card Y : ℝ) ≤ F')
    (h₁ : R₀ * j = (depth y₁ : ℕ)) (h₂ : R₀ * j = (depth y₂ : ℕ))
    (hw : ∀ v σ, w₀.b v σ =
      ScalarGates.unitCost v R₀ A₀ (2 ^ c.taylor) (depth y₁) (depth y₂) j j)
    (hH : 1 ≤ H) (hmesh₁ : Real.log (depth y₁ : ℕ) ≤ rt.mesh * H)
    (hmesh₂ : Real.log (depth y₂ : ℕ) ≤ rt.mesh * H) (hframe : frameBound R₀ A₀ ≤ C₀)
    (hCr : 1 ≤ Cr) (hreg : regular.offset ≤ Cr * ((1 + 2 ^ c.taylor) * κ))
    (hcov : rt.Covers κ ((extra : ℝ) * Cr))
    (pay : ∀ y, AxisPaid x y₀ y g H (κ ^ s') (S y) ∧
      AxisCharge g H (κ ^ s') (w₀.slope y) (S y) ∧
      AxisCharge g H (κ ^ s') (regular.slope y) (S y)) :
    Common (ResetEntry.banks P d fit F q hc K hz φ S
      (sharedFare extra (rampPrice (2 ^ c.taylor) y₁ y₂ j R₀ w₀) regular)
      slot wind shift order x) F' H s' g C₁ (C₂ + C₀) c := by
  obtain ⟨g₀, hg₀, hg, horders⟩ := paid.orders H hH
  exact banks_paid_common P d fit F q hc K hz φ S slot wind shift order x c hy hp hs extra
    y₁ y₂ j R₀ A₀ w₀ regular hκ hm hcount h₁ h₂ hw hg₀ hg hH
    (horders (depth y₁) (depth y₂) hmesh₁ hmesh₂) hframe hreg (paid.copies hCr hcov).1 pay

end ResetEntry
end ArchSlice
end SeedEstimates
end
end SectionConjecture.LogBound
