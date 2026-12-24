import SectionConjecture.LogBound.SignalTerms.Tree

/-!
# One mesh instruction at every raw scale

Lemma 22.1 (`lem:compile5`). Normalizing the mesh length and
both strip widths by the same positive scale leaves the number
of mesh points unchanged. Every occurrence of a leaf has the
same label and its score is multiplied by that scale.
-/

namespace SectionConjecture.LogBound.SignalTerms

noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel
open Pairing ShiftedLattice CAT
open Filter Topology

variable {α : Type} {R H δ : ℝ}

/-- Apply the signal conversion to every shifted occurrence. -/
def dilate (R : ℝ) : Term α → Term α
  | .leaf a t => .leaf a (R * t)
  | .sup u v => (dilate R u).sup (dilate R v)
  | .inf u v => (dilate R u).inf (dilate R v)

private theorem move (R : ℝ) (v : Term α) (s : ℝ) :
    dilate R (v.bump s) = (dilate R v).bump (R * s) := by
  induction v <;> simp [Term.bump, dilate, *, mul_add]

private theorem guard (R : ℝ) (u : Term α) (o : α) (M : ℝ) :
    dilate R (u.guard o M) = (dilate R u).guard o (R * M) := by
  simp only [Term.guard, dilate, mul_neg]

private theorem chain (R : ℝ) (u : ℕ → Term α) (n : ℕ) :
    dilate R (Term.chain u n) = Term.chain (fun i => dilate R (u i)) n := by
  induction n <;> simp only [Term.chain, dilate, *]

private theorem mosaic (R : ℝ) (u v : Term α) (n : ℕ) (δ : ℝ) (t : unitInterval) :
    dilate R (u.mosaic v n δ t) = (dilate R u).mosaic (dilate R v) n (R * δ) t := by
  rw [Term.mosaic, chain, Term.mosaic]
  congr 1
  funext i
  rw [dilate, move, move]
  congr 2 <;> ring

private theorem blend (hR : 0 < R) (u v : Term α) (o : α) (M N δ : ℝ)
    (t : unitInterval) :
    dilate R (Term.blend o M N δ u v t) =
      Term.blend o (R * M) (R * N) (R * δ) (dilate R u) (dilate R v) t := by
  rw [Term.blend, guard, mosaic, Term.blend, ← mul_add, mul_div_mul_left _ _ hR.ne',
    mul_add R δ]

/-- The raw term is obtained by scaling a single instruction at scale one.
In particular, the number of leaves and the choices of gates are fixed. -/
theorem Tree.raw (T : Tree α) (o : α) (H δ : ℝ) (hR : 0 < R) :
    T.term o H δ R = dilate R (T.term o H δ 1) := by
  induction T with
  | leaf a => rw [term, term, guard, dilate, mul_zero, one_mul]
  | mix u v t hu hv => rw [term, term, blend hR, hu, hv, one_mul, one_mul, one_mul]

/-- The format of the whole arithmetic instruction is fixed in advance. -/
theorem Tree.format (T : Tree α) (o : α) (H δ : ℝ) (hR : 0 < R) :
    (T.term o H δ R).size = (T.term o H δ 1).size := by
  rw [T.raw o H δ hR]
  generalize T.term o H δ 1 = u
  induction u <;> simp only [Term.size, dilate, *]

end
end SectionConjecture.LogBound.SignalTerms
