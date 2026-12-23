import SectionConjecture.LogBound.ScalarCopy.Stereo

/-!
# Ordinary scalar labels on the internal band

Sections 14 and 16. Keep the two finite coordinate sets fixed
as the digit band varies. The ordinary coordinates for the two
registers need only identify the original inclusion.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.ScalarCopy

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open DigitWindows Shear Register

variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
variable {f : ∀ j, B j →+ A j} {I J : FI}

/-- The coordinate labels before any subgroup tests. -/
structure Labels (f : ∀ j, B j →+ A j) (I J : FI) where
  region : ℕ → Region
  left : ∀ j, A j ≃+ Columns (I.α ⊕ J.α) (region j)
  right : ∀ j, B j ≃+ Columns J.α (region j)
  include_eq : ∀ j x, left j (f j x) =
    Sum.elim (0 : I.α → Word (region j)) (right j x)

namespace Labels

variable (p : Labels f I J)

variable [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)]

section
variable [M : World]

/-- The fixed index set as used in the grid. -/
@[implicit_reducible] def columns (I : FI) : Ix := ☆(I)

/-- The same internal band for both sets of labels. -/
@[implicit_reducible] def band (i : ★ ℕ) : Band := ☆(p.region i)

/-- Both copies of the first list. -/
@[implicit_reducible] def first (i : ★ ℕ) :
    Hom (wire (twice A) i) ((p.band i).wire ((columns I).sum (columns J))) :=
  ☆(stereo (p.left i).toAddMonoidHom)

/-- Both copies of the second list. -/
@[implicit_reducible] def second (i : ★ ℕ) :
    Hom (wire (twice B) i) ((p.band i).wire (columns J)) :=
  ☆(stereo (p.right i).toAddMonoidHom)

end

/-- Commutativity on the actual paired words, for every index. -/
theorem commutes : ∀ᵂ M, ∀ [ExactWireKit M] (i : ★ ℕ),
    (p.first i).comp (twiceMap f i) =
      ((p.band i).inr (columns I) (columns J)).comp (p.second i) := by
  eventually M =>
  intro _ i
  ext x
  unfold first second twiceMap wire Band.inr Band.mapZ Band.wire columns band Ix.sum at *
  transfer +merge
  exact DFunLike.congr_fun (square (f i) (p.left i).toAddMonoidHom
    (p.right i).toAddMonoidHom (p.include_eq i)) x

omit [∀ j, Alphabet (B j)] in
/-- No coordinates are lost from the ambient grid line. -/
theorem first_bij : ∀ᵂ M, ∀ i : ★ ℕ, (p.first i).Bij := by
  eventually M =>
  intro i
  constructor
  · intro x y h
    unfold first wire Band.wire columns Ix.sum band at *
    transfer +merge [h]
    exact (stereo_bij (p.left i)).1 h
  · intro x
    unfold first wire Band.wire columns Ix.sum band at *
    transfer +merge
    exact (stereo_bij (p.left i)).2 x

omit [∀ j, Alphabet (A j)] in
/-- The full polynomial output is present in the second line. -/
theorem second_bij : ∀ᵂ M, ∀ i : ★ ℕ, (p.second i).Bij := by
  eventually M =>
  intro i
  constructor
  · intro x y h
    unfold second wire Band.wire columns band at *
    transfer +merge [h]
    exact (stereo_bij (p.right i)).1 h
  · intro x
    unfold second wire Band.wire columns band at *
    transfer +merge
    exact (stereo_bij (p.right i)).2 x

end Labels

end
end SectionConjecture.LogBound.ScalarCopy
