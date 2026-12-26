import SectionConjecture.LogBound.Coding.RootCorrection

/-!
# Simultaneous constant jets over a number field

Proof-Bands §3. Given a primitive element β and a coefficient e,
produce a polynomial over ℚ of degree below N[F : ℚ]. At every
conjugate of β its value is the corresponding conjugate of e,
including the whole constant jet to order N. Do the calculation over
ℚ by correcting the variable, then reducing modulo the N-th power
of the minimal polynomial.
-/

namespace SectionConjecture.LogBound.Coding.Interpolation

noncomputable section

open Polynomial IntermediateField

variable {F : Type} [Field F] [NumberField F] {β : F}

/-- A nilpotent displacement of a root is a root of the indicated
power of the polynomial. -/
theorem shifted_root {A : Type} [CommRing A] [Algebra ℚ A] {x y : A} {N : ℕ}
    {f : ℚ[X]} (hx : aeval x f = 0) (hy : (y - x) ^ N = 0) : aeval y (f ^ N) = 0 := by
  obtain ⟨c, hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add (f.map (algebraMap ℚ A)) x (y - x)
  rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap, hx,
    add_sub_cancel, add_zero] at hc
  have he : aeval y f = (c * (y - x) + aeval x (derivative f)) * (y - x) := by
    rw [← hc]
    ring
  rw [map_pow, he, mul_pow, hy, mul_zero]

theorem represent (hβ : ℚ⟮β⟯ = ⊤) (e : F) : ∃ q : ℚ[X], aeval β q = e := by
  have h : e ∈ ℚ⟮β⟯.toSubalgebra := by rw [hβ]; trivial
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic β),
    Algebra.adjoin_singleton_eq_range_aeval] at h
  exact h

/-- Simultaneous rational interpolation in any rational algebra.
In particular, one choice works on both lists and after every
extension of the embedding to a larger coefficient field. -/
theorem interpolate (hβ : ℚ⟮β⟯ = ⊤) (e : F) {N : ℕ} (hN : 0 < N) :
    ∃ b : ℚ[X], b.natDegree < N * Module.finrank ℚ F ∧
      ∀ {A : Type} [CommRing A] [Algebra ℚ A] (σ : F →ₐ[ℚ] A) (x : A),
        (x - σ β) ^ N = 0 → aeval x b = σ e := by
  have hi := Algebra.IsIntegral.isIntegral (R := ℚ) β
  have hf := (minpoly.irreducible hi).separable
  obtain ⟨p, hp⟩ := retract hf (N - 1)
  rw [Nat.sub_add_cancel hN] at hp
  obtain ⟨q, hq⟩ := represent hβ e
  let g := minpoly ℚ β ^ N
  have hd : g.natDegree = N * Module.finrank ℚ F := by
    unfold g
    rw [natDegree_pow, (Field.primitive_element_iff_minpoly_natDegree_eq ℚ β).mp hβ]
  have hg : g ≠ 1 := by
    have h := Module.finrank_pos (R := ℚ) (M := F)
    intro h1
    rw [h1, natDegree_one] at hd
    exact (Nat.mul_pos hN h).ne hd
  refine ⟨q.comp p %ₘ g, ?_, ?_⟩
  · rw [← hd]
    exact natDegree_modByMonic_lt _ ((minpoly.monic hi).pow N) hg
  intro A _ _ σ x hx
  have hσ : aeval (σ β) (minpoly ℚ β) = 0 := by
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have h := congrArg (aeval x) (modByMonic_add_div (q.comp p) g)
  have hz : aeval x g = 0 := shifted_root hσ hx
  rwa [map_add, map_mul, hz, zero_mul, add_zero, aeval_comp, hp hσ hx,
    aeval_algHom_apply, hq] at h

end
end SectionConjecture.LogBound.Coding.Interpolation
