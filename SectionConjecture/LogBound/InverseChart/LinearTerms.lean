import SectionConjecture.LogBound.InverseChart.Arithmetic

/-!
# Integral series for regular functions vanishing at the origin

Trperiod 779–795. Write a function vanishing at the origin as
a polynomial combination of the centred generators. Their common
divisor absorbs the denominators of all the polynomial coefficients.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open MvPowerSeries

variable {k R σ : Type} [Field k] [CommRing R] [Algebra k R] [Fintype σ]
  {q : R →ₐ[k] k} {u : σ → R}

/-- A polynomial combination of the original differences. -/
structure Terms (q : R →ₐ[k] k) (u : σ → R) (r : R) where
  P : σ → MvPolynomial σ k
  eqn : ∑ i, MvPolynomial.aeval (shift q u) (P i) * shift q u i = r

namespace Terms

theorem exists_for (hu : Algebra.adjoin k (Set.range u) = ⊤) {r : R} (hr : q r = 0) :
    Nonempty (Terms q u r) := by
  have hm : r ∈ aug q := hr
  rw [aug_eq q u hu] at hm
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
  have h := shift_generates q u hu
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top] at h
  choose P hP using fun i => h (c i)
  exact ⟨⟨P, by simpa only [hP] using hc⟩⟩

variable {r : R} (t : Terms q u r)

/-- Coefficients needed to express the vanishing function. -/
def data : Set k := ⋃ i, (t.P i).coeff '' (t.P i).support

theorem finite : t.data.Finite :=
  Set.finite_iUnion fun i => (t.P i).support.finite_toSet.image _

variable [CharZero k] {J : Type} {s : Set k} (G : Complexity.Ground s)
  {F : IntermediateField ℚ k} {m : ℕ}

theorem integral (hF : G.field ≤ F) (hm : 0 < m) (hd : G.den ∣ m) (ht : t.data ⊆ s)
    (f : R →ₐ[k] MvPowerSeries J k)
    (hy : ∀ i d, coeff d ((m : k)⁻¹ • f (shift q u i)) ∈ integers F) (n : ℕ) :
    f r ∈ segment (integers F) n := by
  let z := fun i => (m : k)⁻¹ • f (shift q u i)
  have hz (i : σ) : (m : k) • z i = f (shift q u i) :=
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm.ne') _
  have h (i : σ) : z i ∈ segment (integers F) n := fun d _ => hy i d
  have hh (i : σ) : f (shift q u i) ∈ segment (integers F) n := by
    rw [← hz]; exact segment_smul (integers_nat F m) (h i)
  rw [← t.eqn, map_sum]
  refine (segment (integers F) n).sum_mem fun i _ => ?_
  rw [map_mul, ← hz, mul_smul_comm, ← smul_mul_assoc, MvPolynomial.comp_aeval_apply]
  refine (segment (integers F) n).mul_mem (segment_aeval ?_ hh) (h i)
  intro d hd'
  exact multiple_mem G hF hd (ht (Set.mem_iUnion.mpr ⟨i, d, hd', rfl⟩))

end Terms
end
end SectionConjecture.LogBound.InverseChart
