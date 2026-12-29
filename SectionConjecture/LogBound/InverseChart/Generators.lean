import SectionConjecture.LogBound.InverseChart.Tangent
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Quadratic terms in the original variables

Trperiod 779–795. The differences of the original generators
generate the augmentation ideal. Write each element of its square
as a sum of products of two differences with polynomial coefficients.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open MvPolynomial
open scoped Pointwise

variable {k R σ : Type} [Field k] [CommRing R] [Algebra k R]
  (q : R →ₐ[k] k) (u : σ → R)

/-- The full list of centred coordinates. -/
def shift (i : σ) : R := (diff q (u i)).val

@[simp] theorem shift_zero (i : σ) : q (shift q u i) = 0 := (diff q (u i)).property

theorem shift_generates (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    Algebra.adjoin k (Set.range (shift q u)) = ⊤ := by
  refine top_unique (hu ▸ Algebra.adjoin_le ?_)
  rintro _ ⟨i, rfl⟩
  have h := Algebra.subset_adjoin (R := k) (Set.mem_range_self (f := shift q u) i)
  have h' := add_mem h (Subalgebra.algebraMap_mem _ (q (u i)))
  rwa [shift, diff_val, sub_add_cancel] at h'

theorem aug_eq (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    aug q = Ideal.span (Set.range (shift q u)) := by
  let I := Ideal.span (Set.range (shift q u))
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro a ha
    have hx : a ∈ Algebra.adjoin k (Set.range (shift q u)) := by simp [shift_generates q u hu]
    have h : a - algebraMap k R (q a) ∈ I := by
      refine Algebra.adjoin_induction (p := fun r _ => r - algebraMap k R (q r) ∈ I)
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        rw [shift_zero, map_zero, sub_zero]
        exact Ideal.subset_span (Set.mem_range_self i)
      · intro r; simp
      · intro r s _ _ hr hs
        rw [map_add, map_add, add_sub_add_comm]
        exact I.add_mem hr hs
      · intro r s _ _ hr hs
        rw [map_mul, map_mul, show r * s - algebraMap k R (q r) * algebraMap k R (q s) =
          r * (s - algebraMap k R (q s)) + algebraMap k R (q s) * (r - algebraMap k R (q r))
          by ring]
        exact I.add_mem (I.mul_mem_left _ hs) (I.mul_mem_left _ hr)
    rwa [show q a = 0 from ha, map_zero, sub_zero] at h
  · rintro _ ⟨i, rfl⟩; exact shift_zero q u i

theorem quadratic_terms [Fintype σ] (hu : Algebra.adjoin k (Set.range u) = ⊤)
    {r : R} (hr : r ∈ aug q ^ 2) :
    ∃ P : σ × σ → MvPolynomial σ k,
      ∑ ij, aeval (shift q u) (P ij) * (shift q u ij.1 * shift q u ij.2) = r := by
  let v (ij : σ × σ) := shift q u ij.1 * shift q u ij.2
  have hv : Set.range (shift q u) * Set.range (shift q u) = Set.range v := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨(i, j), rfl⟩
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact Set.mul_mem_mul (Set.mem_range_self i) (Set.mem_range_self j)
  rw [sq, aug_eq q u hu, Ideal.span_mul_span, hv] at hr
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hr
  have h := shift_generates q u hu
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top] at h
  choose P hP using fun ij => h (c ij)
  refine ⟨P, ?_⟩
  simp only [hP]
  exact hc

end
end SectionConjecture.LogBound.InverseChart
