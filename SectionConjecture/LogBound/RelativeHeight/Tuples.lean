import SectionConjecture.LogBound.RelativeHeight.Field

/-!
# Height control in finite tuples

Pass between individual elements of the ultrapower and the
ordinary affine height of a point. This comparison involves
one fixed number of coordinates, with no growing degree factor.
-/

open Filter Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

namespace SectionConjecture.LogBound.RelativeHeight

noncomputable section

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  {U : Ultrafilter ℕ} {b : ℕ → ℝ}

variable {σ : Type} [Finite σ]

/-- Entrywise control is equivalent to one joint height bound. -/
theorem tuple (x : ℕ → σ → K) :
    (∀ j, Controlled b (seqGerm U (fun n => x n j))) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in U, affineHeight (x n) ≤ C * b n := by
  let := Fintype.ofFinite σ
  constructor
  · intro h
    choose C hc he using fun j => (controlled_iff _).mp (h j)
    refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hc j, ?_⟩
    filter_upwards [eventually_all.mpr he] with n hn
    rw [Finset.sum_mul]
    exact (affineHeight_le_sum _).trans (Finset.sum_le_sum fun j _ => hn j)
  · rintro ⟨C, hc, he⟩ j
    exact (controlled_iff _).mpr ⟨C, hc, he.mono fun n hn =>
      (height_le_affineHeight (Set.finite_range _) j).trans hn⟩

open Polynomial

/-- A fixed-degree list of coefficients suffices for the projective
height even if specialization drops the degree. The last slot is
zero and covers all the other omitted coefficients. -/
theorem polynomial_bound (P : K[X]) {d : ℕ} (hd : P.natDegree ≤ d) :
    projectiveHeight P.coeff ≤ affineHeight (fun j : Fin (d + 2) => P.coeff j.val) := by
  refine (projectiveHeight_le_affineHeight _).trans (affineHeight_mono (Set.finite_range _) ?_)
  rintro _ ⟨n, rfl⟩
  by_cases h : n < d + 2
  · exact ⟨⟨n, h⟩, rfl⟩
  · refine ⟨⟨d + 1, by omega⟩, ?_⟩
    exact (coeff_eq_zero_of_natDegree_lt (show P.natDegree < d + 1 by omega)).trans
      (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- The specialized coefficient lists of a polynomial over sequences
have uniformly controlled height if all the coefficients do. -/
theorem specializations (P : (ℕ → K)[X])
    (hp : ∀ j, Controlled b (seqGerm U (P.coeff j))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in U,
      projectiveHeight (P.map (Pi.evalRingHom (fun _ : ℕ => K) n)).coeff ≤ C * b n := by
  obtain ⟨C, hc, he⟩ := (tuple
    (fun n (i : Fin (P.natDegree + 2)) => P.coeff i.val n)).mp (fun i => hp i.val)
  refine ⟨C, hc, he.mono fun n hn => ?_⟩
  refine (polynomial_bound _ (natDegree_map_le (p := P))).trans ?_
  simpa only [coeff_map, Pi.evalRingHom_apply] using hn

end
end SectionConjecture.LogBound.RelativeHeight
