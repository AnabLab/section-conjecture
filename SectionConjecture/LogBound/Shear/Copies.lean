import SectionConjecture.LogBound.Register.Exact
import SectionConjecture.LogBound.Register.Paired
import SectionConjecture.LogBound.Shear.Separate

/-!
# Shearing both real copies together

Lemma 17.3 (`lem:inclusion`). Both sides use the same restriction,
before and after switching the order of the copies.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.Shear

noncomputable section

open Ranks
open Register (wire sub inc amount)

variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]

/-- Both real copies of an ordinary register. -/
abbrev twice (A : ℕ → Type) := fun j => A j × A j

/-- The two copies of the *combined* label. -/
abbrev whole (A B : ℕ → Type) := twice (fun j => A j × B j)

/-- The ordinary subgroup tested at each label. -/
def test (f : ∀ j, B j →+ A j) (S : Restrictions A) (T : Restrictions B) :
    Restrictions (fun j => A j × B j) := fun j => mixed (f j) (S j) (T j)

variable [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)]

section
variable [M : World]

/-- The inclusion on the two copies together. -/
@[implicit_reducible] def twiceMap (f : ∀ j, B j →+ A j) (i : ★ ℕ) :
    Hom (wire (twice B) i) (wire (twice A) i) :=
  ☆((f i).prodMap (f i))

/-- Regrouping the paired label for the product of measured states. -/
@[implicit_reducible] def group (A B : ℕ → Type) [∀ j, AddCommGroup (A j)]
    [∀ j, AddCommGroup (B j)] [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)] (i : ★ ℕ) :
    Hom (wire (whole A B) i) ((wire (twice A) i).prod (wire (twice B) i)) :=
  ☆(separate (A i) (B i))

/-- The map on just the paired subgroups in the test. -/
@[implicit_reducible] def inside (f : ∀ j, B j →+ A j)
    (S : Restrictions A) (T : Restrictions B) (i : ★ ℕ) :
    Hom ((sub (Register.paired S) i).prod (sub (Register.paired T) i))
      (sub (Register.paired (test f S T)) i) :=
  ☆(join (f i) (S i) (T i))

end

variable (f : ∀ j, B j →+ A j) (S : Restrictions A) (T : Restrictions B)

/-- Reparametrizing a chosen pair of subgroups is bijective. -/
theorem bij : ∀ᵂ M, ∀ i : ★ ℕ, (inside f S T i).Bij := by
  eventually M =>
  intro i
  constructor
  · intro x y h
    unfold inside sub at *
    transfer +merge [h]
    exact (join_bijective ..).1 h
  · intro x
    unfold inside sub at *
    transfer +merge
    exact (join_bijective (f i) (S i) (T i)).2 x

/-- The clockwise map shears both real copies. The other map
first embeds into the ordinary tested subgroup, then regroups. -/
theorem commutes : ∀ᵂ M, ∀ [ExactWireKit M] (i : ★ ℕ),
    (group A B i).comp ((inc (Register.paired (test f S T)) i).comp (inside f S T i)) =
      (shift (twiceMap f i)).comp
        ((inc (Register.paired S) i).prodMap (inc (Register.paired T) i)) := by
  eventually M =>
  intro _ i
  ext x
  unfold group shift inside twiceMap inc wire sub at *
  transfer +merge
  rfl

/-- Regrouping costs no labels. -/
theorem group_bij (A B : ℕ → Type) [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
    [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)] :
    ∀ᵂ M, ∀ i : ★ ℕ, (group A B i).Bij := by
  eventually M =>
  intro i
  constructor
  · intro x y h
    unfold group wire at *
    transfer +merge [h]
    rcases x with ⟨⟨x,y'⟩,z,w⟩
    rcases y with ⟨⟨r,s⟩,u,v⟩
    simpa [separate, and_assoc, and_left_comm, and_comm] using h
  · intro x
    unfold group wire at *
    transfer +merge
    rcases x with ⟨⟨x,y⟩,z,w⟩
    exact ⟨((x,z),(y,w)), rfl⟩

/-- No shear is needed on a direct product restriction. -/
theorem twice_zero (A B : ℕ → Type) [∀ j, AddCommGroup (A j)]
    [∀ j, AddCommGroup (B j)] [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)] :
    ∀ᵂ M, ∀ [ExactWireKit M] (i : ★ ℕ), twiceMap (A := A) (B := B) 0 i = 0 := by
  eventually M =>
  intro _ i
  ext x
  unfold twiceMap wire at *
  transfer +merge
  rfl

end
end SectionConjecture.LogBound.Shear
