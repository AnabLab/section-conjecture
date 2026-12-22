import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Convert

/-!
# Set coordinates for a chain and one extra subgroup

In the dual label group X, write M for the annihilator of the extra
subgroup. At U ≤ V in the increasing chain of annihilators remove the
digit in V modulo M+U, then the digit in M modulo U. The remainder
lies in U. Set sections suffice in both operations.
-/

namespace SectionConjecture.LogBound.Flags

noncomputable section

variable {X : Type} [AddCommGroup X] {M U V : AddSubgroup X}

/-- A representative in S of each class modulo T that meets S. -/
structure Selector (S T : AddSubgroup X) where
  get : X → X
  mem : ∀ x ∈ S ⊔ T, get x ∈ S
  diff : ∀ x ∈ S ⊔ T, x - get x ∈ T
  same : ∀ x y, x - y ∈ T → get x = get y

/-- Lemma 15.1 (`lem:convolution`), choose a set section even for
nonsplit extensions. For classes in X/T meeting S choose an element
in the intersection, using zero for other classes. -/
theorem selector_exists (S T : AddSubgroup X) : Nonempty (Selector S T) := by
  sorry

/-- Two independent digits at one position in the common chart. -/
structure Step (M U V : AddSubgroup X) where
  u : X → X
  v : X → X
  rest : X → X
  mem : ∀ x ∈ V, rest x ∈ U
  recombine : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ U, ∃ a ∈ V,
    u a = u x ∧ v a = v y ∧ rest a = z
  low : ∀ x ∈ V, ∀ y ∈ V, x - y ∈ U ↔ u x = u y ∧ v x = v y
  high : ∀ x ∈ V, ∀ y ∈ V, x - y ∈ M ⊔ U ↔ v x = v y
  cancel : ∀ x ∈ V, ∀ y ∈ V, u x = u y → v x = v y → x - y = rest x - rest y
  cancel_mod : ∀ x ∈ V, ∀ y ∈ V, v x = v y → (x - y) - (rest x - rest y) ∈ M

namespace Selector

variable (s : Selector M U) (t : Selector V (M ⊔ U))

def first (x : X) := s.get (x - t.get x)
def remainder (x : X) := x - t.get x - s.first t x

/-- Lemma 15.1 (`lem:convolution`), one digit at each of two rows.
The residual after removing t is in M+U. Its chosen representative
in M also lies in V because U ≤ V. -/
theorem outputs (h : U ≤ V) {x : X} (hx : x ∈ V) :
    s.first t x ∈ M ⊓ V ∧ t.get x ∈ V ∧ s.remainder t x ∈ U := by
  sorry

/-- Lemma 15.1 (`lem:convolution`), independence of the last pair
of coordinates from every earlier coordinate. Recombine as
s.first t x + t.get y + z and use the invariance of each selector. -/
theorem independent (h : U ≤ V) (x : X) (hx : x ∈ V) (y : X) (hy : y ∈ V)
    (z : X) (hz : z ∈ U) :
    ∃ a ∈ V, s.first t a = s.first t x ∧ t.get a = t.get y ∧ s.remainder t a = z := by
  sorry

/-- Lemma 15.1 (`lem:convolution`), two tests for equality of
restrictions. Compare the class modulo M + U first. Use `outputs`
for the residual modulo U. -/
theorem detects (h : U ≤ V) {x y : X} (hx : x ∈ V) (hy : y ∈ V) :
    (x - y ∈ U ↔ s.first t x = s.first t y ∧ t.get x = t.get y) ∧
    (x - y ∈ M ⊔ U ↔ t.get x = t.get y) := by
  sorry

def step (h : U ≤ V) : Step M U V where
  u := s.first t
  v := t.get
  rest := s.remainder t
  mem := fun _ hx => (s.outputs t h hx).2.2
  recombine := s.independent t h
  low := fun _ hx _ hy => (s.detects t h hx hy).1
  high := fun _ hx _ hy => (s.detects t h hx hy).2
  cancel x _ y _ hu hv := by
    unfold remainder
    rw [hu, hv]
    abel
  cancel_mod x hx y hy hv := by
    have hx' := (s.outputs t h hx).1.1
    have hy' := (s.outputs t h hy).1.1
    convert M.sub_mem hx' hy' using 1
    unfold remainder
    rw [hv]
    abel

end Selector

theorem step_exists (M : AddSubgroup X) (h : U ≤ V) : Nonempty (Step M U V) := by
  obtain ⟨s⟩ := selector_exists M U
  obtain ⟨t⟩ := selector_exists V (M ⊔ U)
  exact ⟨s.step t h⟩

end
end SectionConjecture.LogBound.Flags
