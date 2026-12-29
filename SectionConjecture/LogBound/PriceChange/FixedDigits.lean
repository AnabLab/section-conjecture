import SectionConjecture.LogBound.PriceChange.Registers

/-!
# Choosing the binary coordinates before the sample

Trmean 53–88 and Proof-PrescribedRows. In the decomposition of a
display, all dimensions and the permutation are arithmetic. The
dyadic property of the ambient register suffices to choose binary
coordinates, and its thermal bound passes to each factor.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit
open LeafTemplates ArchProducts LeafLinks

/-- The factors before any price, side or ultrafilter is chosen.
The last factor carries the spare origin. -/
structure FixedDigits {ι : Type} (X : Reg ι) (g : ℕ) where
  D : Fin g → Reg ι
  B : Reg ι
  π : ∀ i, (∀ j, D j i) × B i ≃ X i

namespace FixedDigits

variable {ι : Type} {X : Reg ι} {g : ℕ} (d : FixedDigits X g)

/-- Put the spare at the first digit of the chart. -/
abbrev padded : Fin (g + 1) → Reg ι := Fin.cons d.B d.D

theorem dyadic (hx : X.Dyadic) (j : Fin (g + 1)) : (d.padded j).Dyadic := by
  obtain ⟨hd, hb⟩ := dyadic_factors hx d.D d.B d.π
  cases j using Fin.cases with
  | zero => exact hb
  | succ j => exact hd j

/-- These are functions of the arithmetic registers alone. -/
def config (hx : X.Dyadic) (j : Fin (g + 1)) (i : ι) : GHZ.Config (d.padded j i) :=
  Classical.choice ((d.dyadic hx j).nonempty_config i)

section Valued

variable {m : ValuedScale ι}

theorem warm (hx : (X.safe m).Warm) (j : Fin (g + 1)) :
    ((d.padded j).safe m).Warm := by
  apply hx.of_dvd
  intro i
  rw [← Fintype.card_congr (d.π i), Fintype.card_prod, Fintype.card_pi]
  cases j using Fin.cases with
  | zero => exact dvd_mul_left _ _
  | succ j => exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _

variable [OperatorBounds]

/-- The displayed point is allowed to depend on the price system. -/
def point (C : PriceSystem ι) (u : Fin g → ℝ) : Hall C (X.safe C.mood) :=
  run (AdmissibleGate.perm (X := TapTemplates.row (fun j => (d.D j).safe C.mood) ◇
      d.B.safe C.mood) (Y := X.safe C.mood) d.π)
    (ValuedProducts.templates C (fun j => (d.D j).safe C.mood) u ⊠ hallO C (d.B.safe C.mood))

theorem displays (C : PriceSystem ι) {u : List ℝ} (d : FixedDigits X u.length)
    (hx : (X.safe C.mood).Warm) : Displays (d.point C u.get) u :=
  ⟨fun j => (d.D j).safe C.mood, d.B.safe C.mood,
    fun j => d.warm hx j.succ, d.π, rfl⟩

end Valued

variable {b : ChargeScale ι}

/-- The same padded registers on a particular thermal scale. -/
abbrev thermal (b : ChargeScale ι) (j : Fin (g + 1)) : ThermalReg b.climate :=
  (d.padded j).post b.climate

theorem active (hs : b.step = b.eps) (hx : (X.safe b.arch).post.Warm)
    (j : Fin (g + 1)) : (d.thermal b j).Warm :=
  warm_post hs (d.warm (warm_safe (b := b) hs hx) j) (d.dyadic hx.dyadic j)

end FixedDigits
end
end SectionConjecture.LogBound.PriceChange
