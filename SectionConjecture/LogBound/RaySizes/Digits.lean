import SectionConjecture.LogBound.Flags.Chart

/-!
# The exact product of the coordinates heated at a given level

Lemma 15.1 and [S, cloud-templates]. At a level i, replace
every coordinate at a lower temperature by a constant. The digit maps
of nonsplit flags are set maps. Use independent prescription on their
ranges, without requiring any coordinate to be a homomorphism.
-/

namespace SectionConjecture.LogBound.RaySizes

noncomputable section
open Flags
open scoped Classical

variable {A : Type} [AddCommGroup A] {n cap : ℕ} {D : Chain A}
    {c : Chart A n} {p q : Profile}

variable (c p)

/-- Only values carried by a tap at level i are distinguished. -/
def above (f : AddChar A ℂ → AddChar A ℂ) (u i : ℕ) : AddChar A ℂ → AddChar A ℂ :=
  if i ≤ u then f else fun _ => 0

/-- Two rows, with a singleton for each inactive position. -/
abbrev Digits (i : ℕ) :=
  ∀ j : Fin n, Set.range (above (c.u j) (p.u j) i) × Set.range (above (c.v j) (p.v j) i)

/-- Coordinates of a single character at the indicated tap. -/
def digits (i : ℕ) (x : AddChar A ℂ) : Digits c p i :=
  fun _ => (⟨_, x, rfl⟩, ⟨_, x, rfl⟩)

/-- Every tuple is attained, including assignments to all slots together. -/
theorem onto (i : ℕ) : Function.Surjective (digits c p i) := by
  intro z
  choose f hf using fun j => (z j).1.property
  choose g hg using fun j => (z j).2.property
  obtain ⟨x, -, hx⟩ := c.independent
    (fun j => if h : j < n then f ⟨j, h⟩ else 0)
    (fun j => if h : j < n then g ⟨j, h⟩ else 0)
    (fun _ _ => ⟨AddSubgroup.mem_top _, AddSubgroup.mem_top _⟩)
  refine ⟨x, funext fun j => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change above (c.u j) (p.u j) i x = (z j).1.val
    rw [← hf j]
    have h := (hx j j.isLt).1
    rw [dite_eq_left j.isLt] at h
    unfold above
    split <;> first | exact h | rfl
  · change above (c.v j) (p.v j) i x = (z j).2.val
    rw [← hg j]
    have h := (hx j j.isLt).2
    rw [dite_eq_left j.isLt] at h
    unfold above
    split <;> first | exact h | rfl

variable {c p}

/-- Equality at the tap is exactly equality on the subgroup. -/
theorem fibres (h : c.Reads D p) (i : ℕ) (x y : AddChar A ℂ) :
    digits c p i x = digits c p i y ↔ x - y ∈ ann (D i) := by
  rw [h]
  constructor
  · intro e
    constructor
    · intro j hj hij
      have t : above (c.u j) (p.u j) i x = above (c.u j) (p.u j) i y :=
        congrArg (fun f : Digits c p i => (f ⟨j, hj⟩).1.val) e
      simpa only [above, ite_eq_left hij] using t
    · intro j hj hij
      have t : above (c.v j) (p.v j) i x = above (c.v j) (p.v j) i y :=
        congrArg (fun f : Digits c p i => (f ⟨j, hj⟩).2.val) e
      simpa only [above, ite_eq_left hij] using t
  · rintro ⟨a, b⟩
    funext j
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change above (c.u j) (p.u j) i x = above (c.u j) (p.u j) i y
      unfold above
      split
      · exact a _ j.isLt ‹_›
      · rfl
    · change above (c.v j) (p.v j) i x = above (c.v j) (p.v j) i y
      unfold above
      split
      · exact b _ j.isLt ‹_›
      · rfl

end
end SectionConjecture.LogBound.RaySizes
