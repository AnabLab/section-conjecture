import SectionConjecture.LogBound.PriceChange.IssuedRoles
import SectionConjecture.LogBound.TorusLevels.DirectIssue
import SectionConjecture.LogBound.TorusLevels.KeyAllocation

/-!
# The two H alphabets at their assigned positions

Trchoice 348–405, trmean 190–222. The time and error positions precede
the common coordinates. Keep their root orders and depths, and use the
same slot, winding and shift on each shared coordinate in both lists.
The outer root of unity is one because the gates already contain their
individual Fourier operations.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.RoleSlots

noncomputable section

open OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux FullRows SignedSamples
open OperandSheets HSlots MarkedCatalogue
open scoped Classical

variable {Δ : Type} [Fintype Δ] {o n : ℕ}
    (layout : Slots Δ o n) (wind : Arc Δ → ℕ+) (shift : Arc Δ → Circle)
    (ord : Orders) (dep : Depths) (k σ : ℝ)

/-- All common slots, including the scalar and moving sampling
coordinates, before a coefficient field is chosen. -/
def Slots.plan : HSlots.Plan (o + n) where
  L := Common Δ
  e := ord.common
  S := dep.common k σ
  slot := layout.common
  wind := wind ∘ shared
  shift := shift ∘ shared
  js := moving true
  jc := moving false

local notation "plan₀" => Slots.plan layout wind shift ord dep k σ

/-- The time and error variables occupy the first summand of the
same arc injection. -/
def Slots.extra : (plan₀).Axes Δ where
  e := ord.extra
  S i := dep.arc k σ (.inl i)
  slot i := layout.arc (.inl i)
  wind i := wind (.inl i)
  shift i := shift (.inl i)
  inj := by
    have h : Sum.elim (fun i => layout.arc (.inl i)) (plan₀).slot = ⇑layout.arc := by
      funext x
      cases x <;> rfl
    rw [h]
    exact layout.arc.injective

variable (V : IntermediateField ℚ qbar) [FiniteDimensional ℚ V]
    {r : ℕ}

/-- The order of time is the original binary mesh, including all
the requested roots at level `r`. -/
def Slots.allocation (hr : r ≤ ord.level) :
    Allocation (o + n) 1 Δ (2 ^ r) k dep.a dep.time.val :=
  HSlots.Plan.allocation V (1 : V) IsPrimitiveRoot.one
    (layout.extra wind shift ord dep k σ) ⟨ord.step r, (ord.step_spec hr).symm⟩ rfl

variable {κ M : ℝ} {hk : 2 ≤ κ} {b j h : ℕ}
    {lead common : GateBlock hk b j h (o + n) M}

/-- Use the actual unstruck lists, with their given coordinate names.
No fresh assignment is made after choosing a direction or a strike. -/
def Slots.labels (hr : r ≤ ord.level)
    (a : BlockLabel lead ord.arc (dep.arc k σ) layout.arc wind shift)
    (c : BlockLabel common ord.common (dep.common k σ) layout.common
      (wind ∘ shared) (shift ∘ shared)) :
    (layout.allocation wind shift ord dep k σ V hr).Labels lead common where
  arc :=
    { order := a.order
      degree := a.degree
      depth := by intro x; cases x <;> exact a.depth _
      position := by intro x; cases x <;> exact a.position _
      winding := by intro x; cases x <;> exact a.winding _
      phase := by intro x; cases x <;> exact a.phase _ }
  internal := c

end
end SectionConjecture.LogBound.PriceChange.RoleSlots
