import SectionConjecture.LogBound.PathCoordinates.Cycles

/-!
# Path coordinates on a fixed division fibre

Lemma 14.1 (`lem:pathdivision`). This is the finite algebraic
calculation after identifying paths with division points.
-/

namespace SectionConjecture.LogBound.PathCoordinates

noncomputable section

open Marking ShortTranslations
open scoped Matrix

variable {h n b d : ℕ} {A : Type} [AddCommGroup A]

/-- A selected root of the endpoint and a marked cycle basis.
The origin in path coordinates is the chosen division point. -/
structure Mark (h n : ℕ) (y : A) where
  root : A
  projects : n • root = y
  basis : Marking.Basis h n A

namespace Mark

variable {y : A} (a r s : Mark h n y)

/-- Addition of the cycle column z subtracts its torsion
point from the endpoint of the reversed path. -/
def point (z : Records h n) : A := a.root - a.basis.map z

/-- Every path record is in the specified fibre. -/
theorem over_point (z : Records h n) : n • a.point z = y := by
  rw [point, smul_sub, a.basis.annihilate, sub_zero, a.projects]

/-- Labels at one fixed marking are determined by their points. -/
theorem injective : Function.Injective a.point :=
  fun _ _ h => a.basis.inj (sub_right_inj.mp h)

/-- Division points with the fixed endpoint are precisely the
path labels in this marking. -/
def fibre : Records h n ≃ {x : A // n • x = y} := by
  refine Equiv.ofBijective (fun z => ⟨a.point z, a.over_point z⟩)
    ⟨fun _ _ h => a.injective (congrArg Subtype.val h), ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨v, hv⟩ := a.basis.onto (a.root - x) (by rw [smul_sub, a.projects, hx, sub_self])
  refine ⟨v, Subtype.ext ?_⟩
  change a.root - a.basis.map v = x
  rw [hv, sub_sub_cancel]

/-- The constant of the pullback is the old root minus the
new one in the old basis. -/
def shift : Records h n := (a.basis.fiber r.root a.root (a.projects.trans r.projects.symm)).choose

/-- The equation determining the displacement. -/
theorem shift_eq : r.root + a.basis.map (a.shift r) = a.root :=
  (a.basis.fiber r.root a.root (a.projects.trans r.projects.symm)).choose_spec.1

/-- Coordinates of a new path in the old marking. -/
def pull (z : Records h n) := linear a.basis r.basis *ᵥ z + a.shift r

/-- The linear and constant terms transport the whole fibre. -/
theorem point_pull (z : Records h n) : a.point (a.pull r z) = r.point z := by
  rw [point, pull, map_add, linear_map, add_comm (r.basis.map z), ← sub_sub,
    ← a.shift_eq r, add_sub_cancel_right, point]

/-- Replacing two successive changes by one preserves the path
as an element of the same fibre. -/
theorem pull_pull (z : Records h n) : a.pull r (r.pull s z) = a.pull s z :=
  a.injective (by rw [point_pull, point_pull, point_pull])

end Mark

end
end SectionConjecture.LogBound.PathCoordinates
