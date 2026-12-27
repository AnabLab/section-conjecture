import SectionConjecture.LogBound.SeedEstimates.GradedChoice
import SectionConjecture.LogBound.SeedEstimates.GradedBasis
import SectionConjecture.LogBound.SeedEstimates.MinorOrders

/-!
# One generic choice of graded minors on the image

The next-rank minors vanish as series over the base itself. Thus
they will vanish even at specializations with nontrivial kernel.
The leading coefficients are kept for a common localization.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame.GradedChoice

open Matrix PowerSeries
open scoped PowerSeries

variable {m n : ℕ} {R : Type} [CommRing R] {d : Fin m → ℤ}
    {B : Matrix (Fin n) (Fin m) R⟦X⟧}

/-- Order and rank tests before inverting the leading coefficients. -/
structure Orders (q : GradedChoice m n) (d : Fin m → ℤ)
    (B : Matrix (Fin n) (Fin m) R⟦X⟧) : Prop where
  degree : ∀ j, d (q.σ j) = q.e j
  rank : q.rankTests d B
  low : ∀ p τ, ∀ k < q.a p, coeff k (q.minorAt B p τ) = 0
  lead : ∀ p, coeff (q.a p) (q.minorAt B p (q.ρ p)) ≠ 0
  fullLow : ∀ k < q.b, coeff k (B.submatrix id q.σ).det = 0
  fullLead : coeff q.b (B.submatrix id q.σ).det ≠ 0

/-- The same selection works for every later specification of the vectors. -/
theorem select [IsDomain R] (d : Fin m → ℤ)
    (hB : (B.map (algebraMap R⟦X⟧ (FractionRing R⟦X⟧))).rank = n) :
    ∃ q : GradedChoice m n, q.Orders d B := by
  classical
  let ι := algebraMap R⟦X⟧ (FractionRing R⟦X⟧)
  obtain ⟨σ,hσ,hr⟩ := graded_basis _ hB d
  rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hσ
  have ha : (B.submatrix id σ).det ≠ 0 := fun h => hσ (by rw [h, map_zero])
  have i := exists_coeff_ne_zero_iff_ne_zero.mpr ha
  let e := d ∘ σ
  choose a ρ hρ using fun p => first_rows ha
    (Subtype.val : StepIx e p → Fin n) Subtype.val_injective
  let q : GradedChoice m n := ⟨e, σ, ρ, a, Nat.find i, id⟩
  refine ⟨q, fun _ => rfl, ?_, fun p => (hρ p).2, fun p => (hρ p).1,
    fun k hk => not_not.mp (Nat.find_min i hk), Nat.find_spec i⟩
  intro p k I J
  by_contra hn
  have hj : (((B.map ι).submatrix id (Subtype.val : StepIx d p → Fin m)).submatrix I J).det ≠ 0 := by
    change ((B.submatrix I fun l => (J l).1).map ι).det ≠ 0
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr hn
  have ht := (le_rank_of_submatrix_det_ne_zero hj).trans (hr p)
  rw [Fintype.card_fin] at ht
  exact (Nat.not_succ_le_self _) ht

end SectionConjecture.LogBound.SeedEstimates.NodeFrame.GradedChoice
