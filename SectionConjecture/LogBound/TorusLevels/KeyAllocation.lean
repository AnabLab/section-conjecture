import SectionConjecture.LogBound.TorusLevels.IssuedDesign
import SectionConjecture.LogBound.FullRows.PointRows

/-!
# The shared slots of one issued H key, before their field

Trchoice 407–425 and trmean 190–205. One H key fixes its slots, root orders,
depths, winds and phases, and those of the time and error axes, before the
coefficients are known. The coefficient field comes last. It is a finite
extension of `ℚ` in `qbar` containing the prescribed primitive root, such as
the field of `BlockModel.ordered_field`, embedded by `algebraMap`. The time
axis has the depth `charge * K ^ α`, and its root order is a multiple of `m₀`.

* `HSlots.Plan`: the shared slots without the field.
* `HSlots.Plan.withField`: the shared slots over a finite extension `V`.
* `HSlots.Plan.Axes`, `Plan.Axes.lift`: the time and error axes, which read only the slots.
* `HSlots.Plan.allocation`: the `Allocation` of `IssuedDesign`.
* `HSlots.Plan.allocation_depth`: a lower bound for all depths of the lead list.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.OperandSheets.HSlots

open OAI.NumberTheory.Transcendence FullRows

/-- The shared slots of an H key before the choice of coefficient field. -/
structure Plan (o : ℕ) where
  L : Type
  [finite : Fintype L]
  e : L → ℕ+
  S : L → ℝ
  slot : L ↪ Fin o
  wind : L → ℕ+
  shift : L → Circle
  js : L
  jc : L

attribute [instance] Plan.finite

variable {o d : ℕ} (P : Plan o) (V : IntermediateField ℚ qbar) [FiniteDimensional ℚ V]
  (z : V) (hz : IsPrimitiveRoot z d)

/-- The shared slots over the finite extension `V`, embedded by `algebraMap`, with the
primitive root `z`. -/
def Plan.withField : HSlots o d where
  L := P.L
  K := V
  number := numberField_of_finiteDimensional V
  e := P.e
  ι := algebraMap V qbar
  S := P.S
  slot := P.slot
  wind := P.wind
  shift := P.shift
  js := P.js
  jc := P.jc
  ζ := z
  hζ := hz

/-- Every element of `V` is a coefficient of the shared slots. -/
theorem Plan.subset_range : (V : Set qbar) ⊆ Set.range (P.withField V z hz).ι :=
  fun _ hx => mem_range_algebraMap hx

/-- The time and error axes of the lead list: they read only the slots of the plan. -/
structure Plan.Axes (Λ : Type) where
  e : Option Λ → ℕ+
  S : Option Λ → ℝ
  slot : Option Λ → Fin o
  wind : Option Λ → ℕ+
  shift : Option Λ → Circle
  inj : Function.Injective (Sum.elim slot P.slot)

variable {P} {Λ : Type} (A : P.Axes Λ)

/-- The time and error axes over the shared slots with field `V`. -/
def Plan.Axes.lift : (P.withField V z hz).ArcAxes Λ where
  e := A.e
  S := A.S
  slot := A.slot
  wind := A.wind
  shift := A.shift
  inj := A.inj

variable {m₀ : ℕ} {K α charge : ℝ}

/-- **The allocation of an H key**: the shared slots over `V`, and the time and error axes,
with the root order of the time axis a multiple of `m₀` and its depth `charge * K ^ α`. -/
def Plan.allocation (hdiv : m₀ ∣ (A.e none : ℕ)) (htime : A.S none = charge * K ^ α) :
    Allocation o d Λ m₀ K α charge where
  slots := P.withField V z hz
  axes := A.lift V z hz
  divides := hdiv
  time := htime

variable (hdiv : m₀ ∣ (A.e none : ℕ)) (htime : A.S none = charge * K ^ α)

@[simp] theorem Plan.allocation_slots_S :
    (Plan.allocation V z hz A hdiv htime).slots.S = P.S := rfl

@[simp] theorem Plan.allocation_slots_e :
    (Plan.allocation V z hz A hdiv htime).slots.e = P.e := rfl

@[simp] theorem Plan.allocation_axes_S :
    (Plan.allocation V z hz A hdiv htime).axes.S = A.S := rfl

@[simp] theorem Plan.allocation_axes_e :
    (Plan.allocation V z hz A hdiv htime).axes.e = A.e := rfl

/-- A common lower bound for the depths of the plan and of the extra axes bounds every depth
of the lead list. -/
theorem Plan.allocation_depth {b : ℝ} (hA : ∀ a, b ≤ A.S a) (hP : ∀ l, b ≤ P.S l) :
    ∀ j, b ≤ Sum.elim (Plan.allocation V z hz A hdiv htime).axes.S
      (Plan.allocation V z hz A hdiv htime).slots.S j
  | .inl a => hA a
  | .inr l => hP l

end SectionConjecture.LogBound.OperandSheets.HSlots
