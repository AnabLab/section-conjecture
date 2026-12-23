import SectionConjecture.LogBound.Division.Formula

/-!
# Simultaneous denominators in an affine chart

For the fixed duplication law in Lemma 12.2, factor through one
principal open and clear denominators for finitely many localized
values. The resulting formulas work over an arbitrary algebra at
which the denominator is a unit.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.Division

noncomputable section

namespace Fractions

variable {k R A : Type} [Field k] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
  {ι σ : Type} (d : R)

/-- Evaluate the localization at a point of the principal open. -/
def lift (q : R →ₐ[k] A) (h : IsUnit (q d)) : Localization.Away d →ₐ[k] A where
  toRingHom := IsLocalization.Away.lift d (show IsUnit (q.toRingHom d) from h)
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply k R (Localization.Away d)]
    exact (IsLocalization.Away.lift_eq d (show IsUnit (q.toRingHom d) from h)
      (algebraMap k R a)).trans (q.commutes a)

theorem lift_apply (q : R →ₐ[k] A) (h : IsUnit (q d)) (r : R) :
    lift d q h (algebraMap R (Localization.Away d) r) = q r :=
  IsLocalization.Away.lift_eq d (show IsUnit (q.toRingHom d) from h) r

theorem lift_comp (q : R →ₐ[k] A) (h : IsUnit (q d)) :
    (lift d q h).comp (IsScalarTower.toAlgHom k R (Localization.Away d)) = q :=
  AlgHom.ext (lift_apply d q h)

/-- A single positive exponent for all the selected values, even
when the family is empty. -/
theorem common [Finite ι] (v : ι → Localization.Away d) :
    ∃ (N : ℕ) (_ : N ≠ 0) (r : ι → R), ∀ j,
      v j * algebraMap R (Localization.Away d) d ^ N =
        algebraMap R (Localization.Away d) (r j) := by
  choose n a ha using fun i => IsLocalization.Away.surj d (v i)
  obtain ⟨m, hm⟩ := Finite.exists_le n
  let N := m + 1
  refine ⟨N, Nat.succ_ne_zero _, fun i => a i * d ^ (N - n i), fun i => ?_⟩
  have h : n i ≤ N := Nat.le_succ_of_le (hm i)
  rw [map_mul, map_pow, ← ha, mul_assoc, ← pow_add, Nat.add_sub_of_le h]

/-- Represent the simultaneous numerator and denominator entries
in the fixed affine coordinates. -/
theorem polynomial [Finite ι] (u : σ → R) (hu : Algebra.adjoin k (Set.range u) = ⊤)
    (v : ι → Localization.Away d) :
    ∃ (b : MvPolynomial σ k) (w : ι → MvPolynomial σ k),
      ∀ {B : Type} [CommRing B] [Algebra k B] (q : R →ₐ[k] B),
        (IsUnit (aeval (q ∘ u) b) ↔ IsUnit (q d)) ∧
        ∀ (h : IsUnit (q d)) (j : ι),
          aeval (q ∘ u) (w j) = aeval (q ∘ u) b * lift d q h (v j) := by
  obtain ⟨N, hN, r, hr⟩ := common d v
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top] at hu
  obtain ⟨b, hb⟩ := hu (d ^ N)
  choose w hw using fun i => hu (r i)
  refine ⟨b, w, ?_⟩
  intro B _ _ q
  have he (p : MvPolynomial σ k) : aeval (q ∘ u) p = q (aeval u p) := by
    rw [comp_aeval_apply]
    rfl
  rw [he, hb, map_pow]
  refine ⟨isUnit_pow_iff hN, ?_⟩
  intro h j
  have hx := congrArg (lift d q h) (hr j)
  rw [map_mul, map_pow, lift_apply, lift_apply] at hx
  rw [he, hw, ← hx, mul_comm]

end Fractions

end
end SectionConjecture.LogBound.Division
