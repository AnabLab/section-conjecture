import SectionConjecture.LogBound.Ranks.Cost
import SectionConjecture.LogBound.Ranks.Smooth

/-!
# The pure graded pieces of Lemma 14.3 (`lem:coefs`)

Count Hodge types only on the pure graded pieces. These indices
label a Hodge-adapted basis, independently of the basis evaluating
polynomials on short intervals.
-/

namespace SectionConjecture.LogBound.Ranks

noncomputable section

variable {h d R : ℕ}

/-- Uncharged lengths, the jet data and both Hodge indices before
identifying the conjugate basis in Lemma 14.3. -/
structure Hodge (h d R : ℕ) where
  L : ℝ
  base : ℝ
  eqs : ℝ
  X : ℝ
  out : ℝ
  jets : ∀ i : Fin R, Smooth h (i.val + 1)
  p : Request h d → ℕ
  q : Request h d → ℕ
  weight : ∀ ν, p ν + q ν = ν.degree
  symmetry : ∀ i j, Nat.card {ν // p ν = i ∧ q ν = j} =
    Nat.card {ν // p ν = j ∧ q ν = i}
  omitted : ℕ
  omitted_le : omitted ≤ d

namespace Hodge

variable (b : Hodge h d R)

/-- Lemma 14.3 (`lem:coefs`), the permutation implementing Hodge
symmetry. Decompose the requests into fibers of the bidegree map,
match opposite fibers by their cardinalities and reassemble. No
conjugation action on the falling factorial basis is required. -/
theorem conjugation :
    ∃ e : Equiv.Perm (Request h d), ∀ ν, b.p ν + b.p (e ν) = ν.degree := by
  let f (ν : Request h d) := (b.p ν, b.q ν)
  let g (ν : Request h d) := (b.q ν, b.p ν)
  let fibers : ∀ c, {ν // f ν = c} ≃ {ν // g ν = c} := by
    rintro ⟨i, j⟩
    apply Classical.choice
    apply Finite.card_eq.mp
    simpa only [f, g, Prod.mk.injEq, and_comm] using b.symmetry i j
  refine ⟨Equiv.ofFiberEquiv fibers, fun ν => ?_⟩
  have hp : b.p (Equiv.ofFiberEquiv fibers ν) = b.q ν :=
    congrArg Prod.snd (Equiv.ofFiberEquiv_map fibers ν)
  rw [hp, b.weight]

/-- Costs in the notation of Lemma 17.1. -/
def costs : Costs h d R where
  L := b.L
  base := b.base
  eqs := b.eqs
  X := b.X
  out := b.out
  jets i := (b.jets i).slice
  index := b.p
  conjugate := b.conjugation.choose
  pair := b.conjugation.choose_spec
  omitted := b.omitted
  omitted_le := b.omitted_le

end Hodge
end
end SectionConjecture.LogBound.Ranks
