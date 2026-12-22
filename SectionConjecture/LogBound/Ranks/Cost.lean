import SectionConjecture.LogBound.Ranks.Slice
import SectionConjecture.LogBound.RankTable

/-!
# Geometric contributions to the rank table

The jet orders are indexed by Fin R, with actual order i+1.
The input size of a full homogeneous basis is evaluated using
Hodge symmetry on the pure graded pieces in Lemma 14.3.
-/

namespace SectionConjecture.LogBound.Ranks

open Module Request

noncomputable section

variable {h d R : ℕ}

/-- Numerical data before summation. The permutation pairs the
Hodge indices of an adapted basis for the pure graded pieces.
Only the counts in each weight are identified with the requests.
There is no claim that the evaluation basis respects the Hodge flag. -/
structure Costs (h d R : ℕ) where
  L : ℝ
  base : ℝ
  eqs : ℝ
  X : ℝ
  out : ℝ
  jets : ∀ i : Fin R, Slice h (i.val + 1)
  index : Request h d → ℕ
  conjugate : Equiv.Perm (Request h d)
  pair : ∀ ν, index ν + index (conjugate ν) = ν.degree
  omitted : ℕ
  omitted_le : omitted ≤ d

namespace Costs

variable (b : Costs h d R)

/-- Totals in Lemma 17.1 (`lem:table`). -/
def charges : Readings.Charges where
  L := b.L
  base := b.base
  eqs := b.eqs
  X := b.X
  out := b.out
  sumX := ∑ i, ((b.jets i).x : ℝ)
  sumC := ∑ i, ((b.jets i).c : ℝ)
  sumI := ∑ i : Fin R, ((i.val + 1 : ℕ) : ℝ)

def sumCX : ℝ := ∑ i, (finrank ℂ (b.jets i).both : ℝ)

def sumG : ℝ := ∑ i, (finrank ℂ (b.jets i).vanish : ℝ)

def sumCN : ℝ := ∑ i, (finrank ℂ (b.jets i).time : ℝ)

/-- Contribution of the polynomial input after removing the
diagonal kernel, with dormant indices still explicit. -/
def full (η : ℝ) : ℝ :=
  count h d * b.L - weight h d + 2 * (1 - η) * ∑ ν, (b.index ν : ℝ)

/-- A quotient line of weight zero, active index R and dormant
index R + omitted is removed in the arc calculation. -/
def hyperplane (η : ℝ) : ℝ := b.full η - (b.L + 2 * (1 - η) * b.omitted)

/-- Lemma 14.3 (`lem:coefs`), second and third formulas of
`eq:M2` after subtracting the diagonal kernel. Pair the Hodge
indices via `b.conjugate` in the total sum. -/
theorem full_eq (η : ℝ) : b.full η = b.charges.J h d η := by
  have hw : (2 * ∑ ν, (b.index ν : ℝ)) = weight h d := by
    have := Finset.sum_add_distrib (s := Finset.univ) (f := fun ν => (b.index ν : ℝ))
      (g := fun ν => (b.index (b.conjugate ν) : ℝ))
    rw [Equiv.sum_comp b.conjugate (fun ν => (b.index ν : ℝ))] at this
    rw [two_mul, ← this, weight]
    push_cast
    simp_rw [← Nat.cast_add, b.pair]
  simp only [full, charges, Readings.Charges.J]
  rw [mul_comm 2, mul_assoc, hw]
  ring

/-- Lemma 14.3 (`lem:coefs`), last sentence. Only an upper bound
on the omitted index is required. -/
theorem hyperplane_ge {η : ℝ} (hη : η ≤ 1) :
    b.charges.J h d η - b.L - 2 * (1 - η) * d ≤ b.hyperplane η := by
  unfold hyperplane
  rw [b.full_eq]
  have ho : (b.omitted : ℝ) ≤ d := by exact_mod_cast b.omitted_le
  linarith only [mul_le_mul_of_nonneg_left ho (show 0 ≤ 2 * (1 - η) by linarith)]

/-- Lemma 12.2 (`lem:equations`) summed as in Theorem 17.4. Use
`Slice.deficit`, bound every term by R^(h−1), then use h > 0. -/
theorem jet_total (hh : 0 < h) : b.charges.sumX - b.charges.sumC ≤ (R : ℝ) ^ h := by
  simp only [charges, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i : Fin R, (R : ℝ) ^ (h - 1) := by
      gcongr with i
      have h1 := (b.jets i).deficit
      have h2 : ((i.val + 1 : ℕ) : ℝ) ^ (h - 1) ≤ (R : ℝ) ^ (h - 1) := by
        gcongr
        exact_mod_cast i.isLt
      have h3 : ((b.jets i).x : ℝ) ≤ (b.jets i).c + ((i.val + 1 : ℕ) : ℝ) ^ (h - 1) := by
        exact_mod_cast h1
      linarith
    _ = (R : ℝ) ^ h := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← pow_succ', Nat.sub_add_cancel hh]

/-- Sums of the three nonconstant scalar ranks in Lemma 17.1
(`lem:table`). Use `Slice.both_dim`, `Slice.vanish_dim` and
`Slice.time_dim` order by order. -/
theorem scalar_totals :
    b.sumCX = b.charges.sumX + b.charges.sumI - R ∧
    b.sumG = b.charges.sumX - R ∧ b.sumCN = b.charges.sumI := by
  refine ⟨?_, ?_, ?_⟩
  · have key : ∀ i : Fin R, (finrank ℂ (b.jets i).both : ℝ) =
        (b.jets i).x + ((i.val + 1 : ℕ) : ℝ) - 1 := fun i => by
      have := (b.jets i).both_dim
      rw [eq_sub_iff_add_eq]
      exact_mod_cast this
    simp only [sumCX, charges, key, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp
  · have key : ∀ i : Fin R, (finrank ℂ (b.jets i).vanish : ℝ) = (b.jets i).x - 1 :=
      fun i => by
        have := (b.jets i).vanish_dim
        rw [eq_sub_iff_add_eq]
        exact_mod_cast this
    simp only [sumG, charges, key, Finset.sum_sub_distrib]
    simp
  · simp only [sumCN, charges, (b.jets _).time_dim]

end Costs

end
end SectionConjecture.LogBound.Ranks
