import SectionConjecture.LogBound.Scored.Lower

/-!
# Wires whose matrix is a relabelled identity

A scored row multiplies each block by the matrix of the wire product of the bank
(`Stack.block`: `A i j * (s j • B.W.gen.mat)`). To read the blocks of a row as the blocks of a
test (`ValuedOutput.test_vol_eq_program`), the wire matrix must be the identity after a
relabelling `r` of its rows: `B.W.gen.mat x q = if r x = q then 1 else 0` (`Wire.Plain`).

This does not follow from the fields of `Wire` (zero volume, the number of ports, an inverse
bound). It holds for the wires that are built from one-leg identities (`Wire.atom`), products
(`Wire.prod`) and reindexings (`Wire.reindex`); these include the origin wire products and the
padded banks.

* `Wire.Plain W r`: the matrix of `W` is the identity after relabelling the rows by `r`.
* `Wire.plain_atom`, `Wire.Plain.prod`, `Wire.Plain.reindex`.
* `Wire.Plain.mul_mat`: multiplying by a plain wire matrix relabels the columns.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Scored

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Presentation
open scoped Classical

variable {X Y Z : Type} [Fintype X] [Fintype Y]

namespace Wire

/-- The matrix of the wire is the identity after relabelling its rows by `r`. -/
def Plain (W : Wire X) (r : X ≃ W.gen.portLayout.port) : Prop :=
  ∀ x q, W.gen.mat x q = if r x = q then 1 else 0

/-- The one-leg identity is plain. -/
theorem plain_atom (y : ℝ) (X : Type) [Fintype X] [Nonempty X] :
    (atom y X).Plain (Equiv.refl X) := by
  intro x
  change ∀ q : X, (Gen.wire y X).mat x q = if x = q then 1 else 0
  intro q
  rw [Gen.wire_mat, Matrix.one_apply]

/-- A product of plain wires is plain. -/
theorem Plain.prod [Nonempty X] [Nonempty Y] {P : Wire X} {Q : Wire Y} {r : X ≃ P.gen.portLayout.port}
    {s : Y ≃ Q.gen.portLayout.port} (hP : P.Plain r) (hQ : Q.Plain s) :
    (P.prod Q).Plain (r.prodCongr s) := by
  rintro ⟨x, y⟩ ⟨a, b⟩
  have h : (P.prod Q).gen.mat (x, y) (a, b) = P.gen.mat x a * Q.gen.mat y b := rfl
  rw [h, hP x a, hQ y b]
  split_ifs with ha hb hc hc hb hc hc
  · rw [mul_one]
  · exact absurd (Prod.ext ha hb) hc
  · exact absurd (congrArg Prod.snd hc) hb
  · rw [mul_zero]
  · exact absurd (congrArg Prod.fst hc) ha
  · rw [zero_mul]
  · exact absurd (congrArg Prod.fst hc) ha
  · rw [zero_mul]

/-- A reindexed plain wire is plain. -/
theorem Plain.reindex {P : Wire X} {r : X ≃ P.gen.portLayout.port} (hP : P.Plain r)
    (e : Y ≃ X) : (P.reindex e).Plain (e.trans r) := by
  intro y q
  exact hP (e y) q

/-- Multiplying by a plain wire matrix relabels the columns. -/
theorem Plain.mul_mat {W : Wire X} {r : X ≃ W.gen.portLayout.port} (hW : W.Plain r)
    {Z : Type} (M : Matrix Z X ℂ) (z : Z) (q : W.gen.portLayout.port) :
    (M * W.gen.mat) z q = M z (r.symm q) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (r.symm q)]
  · rw [hW]
    split_ifs with h
    · rw [mul_one]
    · exact absurd (r.apply_symm_apply q) h
  · intro x _ hx
    have hq : r x ≠ q := fun h => hx (by rw [← h, Equiv.symm_apply_apply])
    rw [hW]
    split_ifs with h
    · exact absurd h hq
    · rw [mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Wire

end

end SectionConjecture.LogBound.Scored
