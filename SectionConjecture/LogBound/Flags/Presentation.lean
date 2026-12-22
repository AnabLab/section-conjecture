import SectionConjecture.LogBound.Flags.Registers

/-!
# The subgroup presentation of §16 (`sec:merge`)

The scalar projection is defined only on the presented subgroup of A.
Its kernel is the full preimage of PI. Only the copy of the scalar
register B in A has a specified lift.
-/

namespace SectionConjecture.LogBound.Flags

noncomputable section

/-- The displayed scalar coordinates of §16 and the digit filtration
of their kernel. The map to B forgets both P and I. -/
structure Presentation where
  A : Type
  C : Type
  X : Type
  O : Type
  [groupA : AddCommGroup A]
  [groupC : AddCommGroup C]
  [groupX : AddCommGroup X]
  [groupO : AddCommGroup O]
  displayed : AddSubgroup A
  project : displayed →+ Scalar C X O
  lift : Scalar C X O →+ displayed
  section_lift : Function.RightInverse lift project
  s : ℕ
  level : Chain project.ker
  start : level 0 = ⊤
  down : Antitone level
  ph : AddSubgroup project.ker
  last : level (s+1) ≤ ph

attribute [instance] Presentation.groupA Presentation.groupC Presentation.groupX Presentation.groupO

namespace Presentation

variable (p : Presentation)

/-- The scalar register B in §16. -/
abbrev B := Scalar p.C p.X p.O

/-- Reassemble the kernel coordinate and the lifted scalar sublist
in the displayed subgroup. -/
def combine : p.project.ker × p.B →+ p.displayed :=
  p.project.ker.subtype.coprod p.lift

theorem project_combine (x : p.project.ker × p.B) : p.project (p.combine x) = x.2 := by
  change p.project (x.1.val + p.lift x.2) = _
  rw [map_add, p.section_lift x.2, AddMonoidHom.mem_ker.mp x.1.property, zero_add]

/-- The kernel coordinate is recovered by subtracting just the
scalar lift. This requires no section of the polynomial projection. -/
theorem combine_injective : Function.Injective p.combine := by
  intro x y e
  have h : x.2 = y.2 := by
    rw [← p.project_combine x, ← p.project_combine y, e]
  refine Prod.ext (Subtype.ext ?_) h
  change x.1.val + p.lift x.2 = y.1.val + p.lift y.2 at e
  rw [h] at e
  exact add_right_cancel e

theorem combine_surjective : Function.Surjective p.combine := by
  intro x
  have h : x - p.lift (p.project x) ∈ p.project.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, p.section_lift (p.project x), sub_self]
  exact ⟨(⟨_, h⟩, p.project x), sub_add_cancel _ _⟩

/-- Registers for the five tests. In particular Q contains all the
kernel variables of the original presentation at P = 0. -/
def registers : Registers where
  A := p.A
  Q := p.project.ker
  C := p.C
  X := p.X
  O := p.O
  inc := p.displayed.subtype.comp p.combine
  inj := p.displayed.subtype_injective.comp p.combine_injective
  s := p.s
  level := p.level
  start := p.start
  down := p.down
  ph := p.ph
  last := p.last

/-- The top test on the displayed coordinates is the whole presented
subgroup. No complement in the ambient group was chosen. -/
theorem full : p.registers.full = p.displayed := by
  change ((⊤ : AddSubgroup p.project.ker).prod (⊤ : AddSubgroup p.B)).map
    (p.displayed.subtype.comp p.combine) = _
  rw [AddSubgroup.prod_top, AddSubgroup.comap_top, ← AddSubgroup.map_map, AddSubgroup.map_top,
    AddMonoidHom.range_eq_top.mpr p.combine_surjective, AddSubgroup.map_top,
    AddSubgroup.range_subtype]

end Presentation

end
end SectionConjecture.LogBound.Flags
