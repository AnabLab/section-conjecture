import SectionConjecture.LogBound.KummerPanel.ChangeRoot
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreSystem

/-!
# The two Legendre maps on root charts

Over a marked base take the charts of the maps c w and
c y w / (1 + (y - 1) w). Inverting the denominator and the
pullback of the two finite nonzero cuts suffices, and these
localizations retain the entire zero section.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily

section Chart

open Polynomial

variable {A : Type} [CommRing A] (c y : A)

def chart : Tab A where
  d := (1 + C (y - 1) * X) * ((C (c * y) * X) ^ 2 - (1 + C (y - 1) * X) ^ 2)
  clear := by
    rw [coeff_zero_eq_eval_zero]
    simp

def bot : (chart c y).L :=
  1 + algebraMap A _ (y - 1) * (chart c y).z

def top : (chart c y).L :=
  algebraMap A _ (c * y) * (chart c y).z

theorem clear : IsUnit (bot c y) ∧ IsUnit (top c y ^ 2 - bot c y ^ 2) := by
  have h := (chart c y).clear_z
  rw [show (chart c y).d = (1 + C (y - 1) * X) *
    ((C (c * y) * X) ^ 2 - (1 + C (y - 1) * X) ^ 2) from rfl] at h
  simp only [eval₂_mul, eval₂_add, eval₂_one, eval₂_sub, eval₂_pow, eval₂_C, eval₂_X] at h
  rw [IsUnit.mul_iff] at h
  exact h

def parameter : (chart c y).L :=
  top c y * ↑((clear c y).1.unit⁻¹)

theorem formula : parameter c y * bot c y = top c y := by
  rw [parameter, mul_assoc, show ↑((clear c y).1.unit⁻¹) * bot c y = (1 : (chart c y).L)
    from (clear c y).1.unit.inv_val, mul_one]

theorem defined (hc : IsUnit c) (hy : IsUnit y) :
    IsUnit (parameter c y * (parameter c y ^ 2 - 1)) := by
  have h : IsUnit (parameter c y * bot c y) := by
    rw [formula]
    exact ((hc.mul hy).map _).mul (chart c y).z_unit
  have h' : IsUnit ((parameter c y ^ 2 - 1) * bot c y ^ 2) := by
    rw [sub_mul, one_mul, ← mul_pow, formula]
    exact (clear c y).2
  exact (IsUnit.mul_iff.mp h).1.mul (IsUnit.mul_iff.mp h').1

end Chart

variable {E : IntermediateField ℚ ℂ} {A : Type} [CommRing A] [Algebra E A]
  (c : Eˣ) (y : Aˣ)

local notation "c₀" => algebraMap E A (c : E)
local notation "D" => (chart c₀ (y : A))

/-- The actual map from the coordinate ring of the Legendre line. -/
def pull : (line E).A →+* (D).L :=
  (line E).lift ((algebraMap A (D).L).comp (algebraMap E A))
    (fun _ => parameter c₀ (y : A)) (by
      simpa [line] using defined c₀ (y : A) (c.isUnit.map _) y.isUnit)

theorem pull_base (k : E) : pull c y (algebraMap E (line E).A k) =
    algebraMap A (D).L (algebraMap E A k) := (line E).lift_base ..

theorem pull_X : pull c y ((line E).X ()) = parameter c₀ (y : A) := (line E).lift_X ..

theorem linear : pull c (1 : Aˣ) ((line E).X ()) =
    algebraMap A _ c₀ * (chart c₀ 1).z := by
  rw [pull_X]
  simpa [bot, top] using formula c₀ 1

variable (m : ℕ+)

def power : (line E).A →+* ((D).pow m).L := ((D).toPow m).comp (pull c y)

theorem power_base (k : E) : power c y m (algebraMap E _ k) =
    algebraMap A _ (algebraMap E A k) := by
  rw [power, RingHom.comp_apply, pull_base, Tab.toPow_base]

theorem power_linear : power c (1 : Aˣ) m ((line E).X ()) =
    algebraMap A _ c₀ * ((chart c₀ 1).pow m).z ^ (m : ℕ) := by
  rw [power, RingHom.comp_apply, linear, map_mul, Tab.toPow_base]
  exact congrArg (_ * ·) (Tab.toPow_z (chart c₀ 1) m)

theorem power_formula :
    power c y m ((line E).X ()) *
      (1 + algebraMap A _ ((y : A) - 1) * ((D).pow m).z ^ (m : ℕ)) =
    algebraMap A _ (c₀ * y) * ((D).pow m).z ^ (m : ℕ) := by
  have h := congrArg ((D).toPow m) (formula c₀ y)
  rw [bot, top, map_mul, map_add, map_one, map_mul, Tab.toPow_base, Tab.toPow_z,
    map_mul, Tab.toPow_base, Tab.toPow_z] at h
  rw [power, RingHom.comp_apply, pull_X]
  exact h

/-- Both maps have the required common line coordinate. -/
theorem pulls : Pulls ((chart c₀ 1).pow m) (power c (1 : Aˣ) m) ((D).pow m)
    (power c y m) c₀ y (m : ℕ) := by
  refine ⟨(line E).X (), power_linear c m, power_formula c y m, ?_⟩
  intro T _ l r h e
  apply (line E).ext_ring
  · intro k
    rw [RingHom.comp_apply, RingHom.comp_apply, power_base, power_base]
    exact h _
  · rintro ⟨⟩
    exact e

end SectionConjecture.LogBound.KummerPanel.Legendre
