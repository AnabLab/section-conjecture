import SectionConjecture.LogBound.MarkedSamples.Height

/-!
# Nondegeneration of the root equations at a closed sample

For Proposition 12.1(3) it suffices to preserve one nonvanishing
coefficient of each polynomial in the last variable. This gives one
principal open, defined before invoking the packet theorem.
-/

open OAI.NumberTheory.Transcendence.Arith
open MvPolynomial Elim

namespace SectionConjecture.LogBound.Branches

noncomputable section

variable {K T ι κ : Type} [Field K] [CommRing T] [Algebra ℤ K]

private theorem at_value (e : T →ₐ[ℤ] K) (x : ι → T) (y : T)
    (P : MvPolynomial (Option ι) ℤ) :
    e (aeval (snoc x y) P) = (atTuple (e ∘ x) P).eval (e y) := by
  rw [comp_aeval_apply, eval_atTuple]
  congr 2
  funext i
  cases i <;> rfl

/-- A nonzero element of the unmarked ring suffices for one equation. -/
theorem root_open (e : T →ₐ[ℤ] K) (he : Function.Injective e) {x : ι → T} {y : T}
    {P : MvPolynomial (Option ι) ℤ} (hp : Holds (e ∘ x) P (e y)) :
    ∃ a : T, a ≠ 0 ∧ ∀ {L : Type} [Field L] (u : T →ₐ[ℤ] L),
      u a ≠ 0 → Holds (u ∘ x) P (u y) := by
  obtain ⟨j,hj⟩ : ∃ j, (atTuple (e ∘ x) P).coeff j ≠ 0 := by
    by_contra! hn
    exact hp.1 (Polynomial.ext (fun j => (hn j).trans (Polynomial.coeff_zero _).symm))
  let Q := (optionEquivLeft ℤ ι P).coeff j
  have h : aeval (snoc x y) P = 0 := he (by rw [at_value, hp.2.eq_zero, map_zero])
  refine ⟨aeval x Q, ?_, ?_⟩
  · intro hz
    apply hj
    rw [coeff_atTuple]
    exact (comp_aeval_apply x e Q).symm.trans (by rw [hz, map_zero])
  intro L inst u hu
  refine ⟨fun hz => hu ?_, ?_⟩
  · rw [comp_aeval_apply]
    change aeval (u ∘ x) ((optionEquivLeft ℤ ι P).coeff j) = _
    rw [← coeff_atTuple, hz, Polynomial.coeff_zero]
  · rw [Polynomial.IsRoot, ← at_value, h, map_zero]

variable [IsDomain T] [Fintype ι] [Fintype κ]

/-- Joint affine height at every number field specialization in the open. -/
theorem height_open (e : T →ₐ[ℤ] K) (he : Function.Injective e) {x : ι → T} {w : κ → T}
    {m : ℕ} (hm : 0 < m) {d : ℝ} (hd : 1 ≤ d)
    (hp : ∀ i, ∃ P : MvPolynomial (Option ι) ℤ,
      IntMvSize d d P ∧ Holds (e ∘ x) P (e (m * w i))) :
    ∃ a : T, a ≠ 0 ∧ ∀ {L : Type} [Field L] [NumberField L] (u : T →ₐ[ℤ] L),
      u a ≠ 0 → 1 + affineHeight (u ∘ w) ≤
        cost ι κ (m : ℚ)⁻¹ * d * (1 + affineHeight (u ∘ x)) := by
  choose P size roots using hp
  choose a hn ha using fun i => root_open e he (x := x) (y := m * w i) (roots i)
  refine ⟨∏ i, a i, Finset.prod_ne_zero_iff.mpr (fun i _ => hn i), ?_⟩
  intro L _ _ u hu
  rw [map_prod, Finset.prod_ne_zero_iff] at hu
  apply tuple_height _ hd
  intro i
  refine ⟨P i, _, size i, ha i u (hu i (Finset.mem_univ i)), ?_⟩
  rw [Function.comp_apply, map_mul, map_natCast, map_inv₀, map_natCast,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]

end
end SectionConjecture.LogBound.Branches
