import OAI.AlgebraicGeometry.ZilberPink.Grid.Lattice.Bijection

/-!
# The shear on two registers

Lemma 17.3 (`lem:inclusion`). Work before any of the measured
restrictions are imposed. There is no splitting assumption on
the sequence that presents the first register.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.Shear

noncomputable section

variable [M : World] [Arith M] [ExactWireKit M]
  {A B C D E F : Wire} {ρ : ★ ℝ} {b : ValuedLattice ρ}

/-- The upper triangular change of coordinates of §16. -/
def shift (f : Hom B A) : Hom (A.prod B) (A.prod B) :=
  (Hom.fst A B + f.comp (Hom.snd A B)).prod (Hom.snd A B)

omit [Arith M] in
/-- The inverse needs only a sign change. -/
theorem undo (f : Hom B A) : (shift (-f)).comp (shift f) = Hom.id (A.prod B) := by
  ext x
  simp [shift]

/-- Both maps preserve the product whenever the inclusion is
an arrow on the identical scalar sublist. -/
theorem arrow {f : Hom B A} {X : b.Obj A} {Y : b.Obj B} (h : Arr f Y X) :
    Arr (shift f) (prod X Y) (prod X Y) := by
  rw [arr_prod, shift, Hom.fst_prod, Hom.snd_prod]
  exact ⟨(arr_fst X Y).add (h.comp (arr_snd X Y)), arr_snd X Y⟩

/-- Lemma 17.3. The product is unchanged on pullback by the shear. -/
theorem fixes {f : Hom B A} {X : b.Obj A} {Y : b.Obj B} (h : Arr f Y X) :
    pull (shift f) (prod X Y) = prod X Y := by
  have hi := Hom.inj_of_leftInverse (undo f)
  refine (eq_of_size_le (arrow h).le_pull ?_).symm
  rw [← size_push_inj hi]
  exact size_mono (push_pull_le ..)

/-- A bijective reparametrization of a tested subgroup does not
affect its measured size. -/
theorem size_reparam {i : Hom C D} (hi : i.Bij) (X : b.Obj D) :
    size (pull i X) = size X := by
  rw [← size_push_inj hi.inj, push_pull hi.surj]

/-- After undoing the shear and the ordering of the real copies,
each tested restriction reads the sum of the two original lengths. -/
theorem paired {f : Hom B A} {X : b.Obj A} {Y : b.Obj B} (h : Arr f Y X)
    (p : Hom C A) (q : Hom D B) (split : Hom E (A.prod B)) (k : Hom F E)
    (i : Hom (C.prod D) F) (hi : i.Bij)
    (square : split.comp (k.comp i) = (shift f).comp (p.prodMap q)) :
    size (pull k (pull split (prod X Y))) = size (pull p X) + size (pull q Y) := by
  rw [← size_reparam hi, ← pull_comp, ← pull_comp, square,
    pull_comp, fixes h, pull_prodMap, size_prod]

end
end SectionConjecture.LogBound.Shear
