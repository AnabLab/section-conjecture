import SectionConjecture.LogBound.PriceChange.ArrayGroup
import SectionConjecture.LogBound.PriceChange.GroupBudget
import SectionConjecture.LogBound.PriceChange.MovingBudget
import SectionConjecture.LogBound.PriceChange.ScalarBudget

/-!
# Pole charges on the physical marking array

Trchoice 6–9 and trwindow 209–221. The actual preparations at a
request and test have common menus. Use those menus to pay for all
moving and scalar piles. Only the normalized depth at the pole of
each preparation contributes to its charge on the common bank.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open VolumeComparison Puiseux Presentation Circuit CAT
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts Schanuel.ThermalPrice MovingGates
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet Classical

local instance arrayPitSky : InterpolationSystem := recovery.sky

variable {F : Type} [Field F] [NumberField F]

/-- The ratio of depth to root order only has to agree at the pole.
The other slots do not contribute, even when their depths change. -/
theorem PriceChange.GroupBudget.pit_rename_axis {L X : Type} [Fintype L] [Fintype X]
    {d : L → ℕ+} {e : X → ℕ+} (u : GrowthBudget F d) (ψ : L ↪ X)
    {T : L → ℝ} {S : X → ℝ} {x : L} (off : ∀ y, y ≠ x → u.m y = 0)
    (hr : T x / (d x : ℕ) = S (ψ x) / (e (ψ x) : ℕ)) :
    (u.rename ψ e).pit S = u.pit T := by
  rw [GrowthBudget.pit, GrowthBudget.pit, GrowthBudget.rename_m, depth_pad]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Function.comp_apply]
  by_cases hy : y = x
  · rw [hy, hr]
  · rw [off y hy, Int.cast_zero, mul_zero, mul_zero]

namespace SeedEstimates.ArchSlice

open PriceChange

namespace Paired

variable [OriginalSpaceLaws] {k η J α t : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {G : ℝ} {M : ℕ} (v : Paired a ι I w η J α t G M)
    (φ : F →+* qbar) (n b : ℕ)

/-- Every moving wire puts its pole at the common cusp. -/
theorem movingBudget_axis :
    ∀ y, y ≠ .inl false → (v.movingBudget φ n b).m y = 0 := by
  apply v.moving.commonBudget_one_axis (v.wireBudgets φ n b) v.moving.prep.pile
  intro j y hy
  rw [wireBudgets, Wire.wireBudget_pole, ← (v.moving.r j).cusp, pin, Pi.single_eq_of_ne hy]

/-- The scalar pile only charges its private cusp coordinate. -/
theorem scalarBudget_axis : ∀ y, y ≠ false → (v.scalarBudget φ n b).m y = 0 := by
  intro y hy
  rw [scalarBudget, GrowthBudget.dilate_m]
  simp only [CuspBudget.wire, paidZero, pin, Pi.single_eq_of_ne hy, mul_zero]

end Paired

namespace MarkedArray

local instance pitRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] [Nonempty Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    (v : MarkedArray a ι w η J α e G M entry) (i : Request h d × Test)
    {X : Type} (φ : F →+* qbar) (ψ : ∀ j, (v.pairAt i j).moving.Variables ↪ X)
    (ξ : Fin (Plant.Readings.count Γ m i) → Bool ↪ X)
    {p : X → ℕ+} {S : X → ℝ} (n : ℕ)

/-- Put the two actual piles at each marking into the bank and add
the allowance for the terminal actions. -/
def arrayBudget (b : ℕ) (last : GrowthBudget F p) : GrowthBudget F p :=
  GroupBudget.price
    (fun j => ((v.pairAt i j).movingBudget φ n b).rename (ψ j) p)
    (fun j => ((v.pairAt i j).scalarBudget φ n b).rename (ξ j) p) last

set_option maxHeartbeats 400000 in
/-- The pole estimate for `physical_fits`. The event of retained samples
is chosen before the terminal budget. The two cusp slots may coincide. -/
theorem array_pit [Fintype X] {r : ℕ} (hn : n = r + 3)
    {m₀ m₁ : Menu} (hm : ∀ j, (v.pairAt i j).moving.prep.meal.menu = m₀)
    (hm' : ∀ j, (v.pairAt i j).scalar.prep.meal.menu = m₁)
    (x y : X) (hx : ∀ j, ψ j (.inl false) = x) (hy : ∀ j, ξ j false = y)
    (hS : ∀ t, 0 < S t)
    (hr : ∀ j, (v.pairAt i j).moving.commonDepths (.inl false) /
      ((v.pairAt i j).moving.commonOrders (.inl false) : ℕ) = S x / (p x : ℕ))
    (hr' : ∀ j, (v.pairAt i j).scalar.ℓ.S false /
      ((v.pairAt i j).scalar.ℓ.e false : ℕ) = S y / (p y : ℕ))
    {E H : ℝ} (allow : 10 * gateAllowance m₀ + 5 * gateAllowance m₁ + E ≤ H) :
    ∀ᶠ l in U, ∀ last : GrowthBudget F p,
      VolumeComparison.tick (τ l) * (5 * last.pit S) ≤ PeriodBounds.signal k r * E →
      VolumeComparison.tick (τ l) * (5 * (v.arrayBudget i φ ψ ξ n (τ l) last).pit S) ≤
        PeriodBounds.signal k r * H := by
  have retain {P : ℕ → Prop} (hp : ∀ᶠ b in a.c.pod.b.U, P b) : ∀ᶠ l in U, P (τ l) := by
    rw [a.filter] at hp
    exact ThermalSamples.days.mp hp
  have pair := eventually_all.mpr fun j =>
    ((v.pairAt i j).movingBudget_pit φ n hn).and ((v.pairAt i j).scalar_pit φ n hn)
  have hs := PeriodBounds.signal_pos (show 1 < k from one_lt_two.trans_le a.c.large) r
  let : Nonempty (Fin (Plant.Readings.count Γ m i)) :=
    ⟨⟨0, Plant.Readings.count_pos Γ m i⟩⟩
  filter_upwards [retain pair] with l hl
  intro last hlast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left allow hs.le)
  unfold arrayBudget
  refine GroupBudget.pit _ _ last x y ?_ ?_ ?_ ?_ hlast hS
  · exact fun j => GroupBudget.rename_one_axis _ _ _ (hx j)
      ((v.pairAt i j).movingBudget_axis φ n (τ l))
  · exact fun j => GroupBudget.rename_one_axis _ _ _ (hy j)
      ((v.pairAt i j).scalarBudget_axis φ n (τ l))
  · intro j
    rw [GroupBudget.pit_rename_axis _ _ ((v.pairAt i j).movingBudget_axis φ n (τ l))
      (T := (v.pairAt i j).moving.commonDepths) (by rw [hx j]; exact hr j)]
    refine (hl j).1.trans_eq ?_
    rw [← hm j, gateAllowance_menu]
    ring
  · intro j
    rw [GroupBudget.pit_rename_axis _ _ ((v.pairAt i j).scalarBudget_axis φ n (τ l))
      (T := (v.pairAt i j).scalar.ℓ.S)
      (by rw [hy j, ← (v.pairAt i j).scalar_orders]; exact hr' j)]
    refine (hl j).2.trans_eq ?_
    rw [← hm' j, gateAllowance_menu]
    ring

end MarkedArray
end SeedEstimates.ArchSlice

end
end SectionConjecture.LogBound
