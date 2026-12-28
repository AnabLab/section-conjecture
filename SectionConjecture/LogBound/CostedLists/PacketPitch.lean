import SectionConjecture.LogBound.PriceChange.RatesCommon
import SectionConjecture.LogBound.CostedLists.PacketTable

/-!
# One depth schedule for all the blocks of an issued packet

Trchoice 34–104, trcal 473–475. The linear coefficients of the
perturbation, error and deep coordinate coincide. Include the time
coefficient in the floor without increasing the ceiling for the
ordinary terminal steps.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open PriceChange.RoleSlots CostedLists OperandCosts

variable (C₀ C time κ α : ℝ) (h₀ : 0 < C₀) (hC : 0 < C) (ht : 0 < time)
    (hκ : 0 < κ)

/-- The actual role depths at one packet. The scalar auxiliary uses
the same pitch as its cusp. The error coefficient is the one used in
the bound on the allocated H axes. -/
def PriceChange.RoleSlots.Depths.atPitch : Depths where
  Sm := ⟨C₀ * κ, mul_pos h₀ hκ⟩
  Ss := ⟨C₀ * κ, mul_pos h₀ hκ⟩
  auxiliary := ⟨C₀ * κ, mul_pos h₀ hκ⟩
  deep := ⟨C, hC⟩
  delta := ⟨C, hC⟩
  error := ⟨C, hC⟩
  time := ⟨time, ht⟩
  a := α

namespace CostedLists.PacketTable

variable {I J L : Type} (t : PacketTable I J L)

/-- The extra minimum pays the time axis. The ceiling already pays
the deep coordinate through the equal perturbation coefficient. -/
def withPitch : PacketTable I J L :=
  { t with
    cusp := C₀
    delta := C
    deep := min C time
    hcusp := h₀
    hdelta := hC
    hdeep := lt_min hC ht }

variable [Fintype I] [Fintype J] [Fintype L]

local notation "D" => Depths.atPitch C₀ C time κ α h₀ hC ht hκ
local notation "rt" => PacketTable.rates (withPitch C₀ C time h₀ hC ht t)

/-- All the pitch comparisons used in the ordinary, H and terminal
tests. They hold independently of the other entries of the table. -/
theorem pitch_bounds :
    (rt).floor ≤ (D).pitchFloor C₀ ∧ (rt).floor ≤ (D).error.val ∧
    (rt).floor ≤ (D).time.val ∧ (D).pitchCeiling C₀ ≤ (rt).ceiling := by
  change min 1 (min C₀ (min C (min C time))) ≤ min 1 (min C₀ (min C C)) ∧
    min 1 (min C₀ (min C (min C time))) ≤ C ∧
    min 1 (min C₀ (min C (min C time))) ≤ time ∧
    max 1 (max C₀ (max C C)) ≤ max 1 (max C₀ (max C (min C time)))
  simp only [min_self, max_self, min_eq_right (min_le_left C time),
    max_eq_left (min_le_left C time)]
  exact ⟨min_le_min le_rfl (min_le_min le_rfl (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), le_rfl⟩

/-- Apply the depth test at a non-time axis of the common calculation
with its original slope. -/
theorem pitch_axis {Δ : Type} {s g H v : ℝ} (paid : (rt).Paid κ g)
    (hk : 1 ≤ κ) (hs : s ≤ 1) (hH : 1 ≤ H)
    (hv : (rt).Covers κ ((v + 1) / H)) (y : PriceChange.RoleSlots.Common Δ) :
    AxisCharge g H (κ ^ s) v ((D).common κ s y) :=
  (D).rates_axisCharge rt paid h₀ hk hs rfl rfl rfl
    (t.pitch_bounds C₀ C time κ α h₀ hC ht hκ).1 hH hv y

end CostedLists.PacketTable
end SectionConjecture.LogBound
