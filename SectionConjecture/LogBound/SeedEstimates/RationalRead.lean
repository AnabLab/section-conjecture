import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Equations and output of the central operations

For #2721, trmark 7–31. A test for an inverse image appends linear
equations on the original inputs. The rational left inverse is used
only on that subspace. The formulas work over any receiving field,
so the same equations can be used at the two complex centres.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open Matrix Function OAI.NumberTheory.Transcendence.Groups

/-- Rational equations on the inputs, and a matrix for the output on their kernel. -/
structure RationalRead (W I : Type) where
  rows : Type
  test : Matrix rows W ℚ
  out : Matrix I W ℚ
  [finite : Fintype rows]
  [dec : DecidableEq rows]

namespace RationalRead

attribute [instance] finite dec

variable {W Z I J : Type} [Fintype W] [Fintype Z] [Fintype I] [Fintype J]
  [DecidableEq W] [DecidableEq I] [DecidableEq J]
  {L : Type} [Field L] [CharZero L]

/-- Evaluate the relation in the original coordinates. -/
def Reads (a : RationalRead W I) (x : W → L) (y : I → L) : Prop :=
  a.test.map (algebraMap ℚ L) *ᵥ x = 0 ∧ a.out.map (algebraMap ℚ L) *ᵥ x = y

def start (W : Type) [DecidableEq W] : RationalRead W W :=
  ⟨Empty, 0, 1⟩

def join (a : RationalRead W I) (b : RationalRead Z J) : RationalRead (W ⊕ Z) (I ⊕ J) :=
  ⟨a.rows ⊕ b.rows, fromBlocks a.test 0 0 b.test, fromBlocks a.out 0 0 b.out⟩

def after (a : RationalRead W I) (f : Matrix J I ℚ) : RationalRead W J :=
  ⟨a.rows, a.test, f * a.out⟩

/-- In an inverse image the additional rows force the former output
to lie in the range of f. No complement is used on the target flags. -/
def before (a : RationalRead W J) (f : Matrix J I ℚ) (g : Matrix I J ℚ) :
    RationalRead W I :=
  ⟨a.rows ⊕ J, fromRows a.test (f * (g * a.out) - a.out), g * a.out⟩

theorem reads_start (x y : W → L) : (start W).Reads x y ↔ x = y := by
  simp only [Reads, start, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _), zero_mulVec, one_mulVec]
  exact ⟨And.right, fun e => ⟨rfl, e⟩⟩

omit [Field L] [CharZero L] in
private theorem by_sides {A B : Type} {x : A → L} {y : B → L} {z : A ⊕ B → L} :
    Sum.elim x y = z ↔ x = z ∘ Sum.inl ∧ y = z ∘ Sum.inr := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    funext i
    cases i <;> rfl

omit [CharZero L] in
private theorem by_zero {A B : Type} {x : A → L} {y : B → L} :
    Sum.elim x y = (0 : A ⊕ B → L) ↔ x = 0 ∧ y = 0 :=
  by_sides

omit [DecidableEq W] [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
theorem reads_join (a : RationalRead W I) (b : RationalRead Z J) (x : W ⊕ Z → L)
    (y : I ⊕ J → L) :
    (a.join b).Reads x y ↔
      a.Reads (x ∘ Sum.inl) (y ∘ Sum.inl) ∧ b.Reads (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  dsimp only [Reads, join]
  simp only [fromBlocks_map, Matrix.map_zero _ (map_zero _),
    fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, by_sides]
  exact and_and_and_comm

omit [DecidableEq W] [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem reads_after (a : RationalRead W I) (f : Matrix J I ℚ) (x : W → L) (y : J → L) :
    (a.after f).Reads x y ↔ ∃ z, a.Reads x z ∧ f.map (algebraMap ℚ L) *ᵥ z = y := by
  simp only [Reads, after, Matrix.map_mul, ← mulVec_mulVec]
  exact ⟨fun h => ⟨_, ⟨h.1, rfl⟩, h.2⟩, by rintro ⟨_, ⟨h, rfl⟩, e⟩; exact ⟨h, e⟩⟩

omit [DecidableEq W] in
theorem reads_before (a : RationalRead W J) (f : Matrix J I ℚ) (g : Matrix I J ℚ)
    (left : g * f = 1) (x : W → L) (y : I → L) :
    (a.before f g).Reads x y ↔ a.Reads x (f.map (algebraMap ℚ L) *ᵥ y) := by
  have split : g.map (algebraMap ℚ L) * f.map (algebraMap ℚ L) = 1 := by
    rw [← Matrix.map_mul, left, Matrix.map_one _ (map_zero _) (map_one _)]
  have subtract (B C : Matrix J W ℚ) : (B - C).map (algebraMap ℚ L) =
      B.map (algebraMap ℚ L) - C.map (algebraMap ℚ L) := by
    ext
    simp
  dsimp only [Reads, before]
  simp only [fromRows_map, subtract, Matrix.map_mul,
    fromRows_mulVec, sub_mulVec, ← mulVec_mulVec, by_zero]
  constructor
  · rintro ⟨⟨h, he⟩, rfl⟩
    exact ⟨h, (sub_eq_zero.mp he).symm⟩
  · rintro ⟨h, he⟩
    have cancel : g.map (algebraMap ℚ L) *ᵥ f.map (algebraMap ℚ L) *ᵥ y = y := by
      rw [mulVec_mulVec, split, one_mulVec]
    rw [he, cancel, sub_self]
    exact ⟨⟨h, rfl⟩, rfl⟩

end RationalRead
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
