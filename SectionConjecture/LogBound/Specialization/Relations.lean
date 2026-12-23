import SectionConjecture.LogBound.Equations.Jacobian
import SectionConjecture.LogBound.Specialization.Lift
import SectionConjecture.LogBound.Specialization.Open

/-!
# Simultaneous specialization of a nonsingular system and a height estimate

A single open in the original affine locus of §11 preserves all
the properties of the undivided tuple needed for Lemma 12.2
(`lem:equations`). Specialization to a closed point need not be
injective on the coordinate algebra.
-/

open MvPolynomial OAI.NumberTheory.Transcendence.Arith

namespace SectionConjecture.LogBound.Specialization

open Equations

noncomputable section

variable {k L σ τ : Type} [Field k] [Field L] [Algebra k L] [Finite τ]
  {a : σ → L} {S : Subalgebra k L} {h : ℕ}
  {w : τ → S} {E : Relations.System k τ h}

/-- One product of diagonal partials guards the Jacobian rank.
The equations themselves hold identically in the coordinate ring. -/
theorem guard (he : E.At (S.val ∘ w)) :
    ∃ t : S, t ≠ 0 ∧ ∀ {M : Type} [Field M] [Algebra k M] (g : S →ₐ[k] M),
      g t ≠ 0 → E.At (g ∘ w) := by
  classical
  let := Fintype.ofFinite ↥(E.freeᶜ)
  let u (j : ↥(E.freeᶜ)) := aeval w (pderiv j.val (E.poly j))
  refine ⟨∏ j, u j, Finset.prod_ne_zero_iff.mpr ?_, ?_⟩
  · intro j _ hj
    have h := congrArg S.val hj
    rw [map_zero] at h
    exact he.pivot j (by rw [Function.comp_def, ← comp_aeval_apply]; exact h)
  intro M _ _ g hg
  rw [map_prod, Finset.prod_ne_zero_iff] at hg
  constructor
  · intro j
    have h := he.vanish j
    rw [Function.comp_def, ← comp_aeval_apply, map_eq_zero_iff _ Subtype.val_injective] at h
    rw [Function.comp_def, ← comp_aeval_apply, h, map_zero]
  · intro j
    rw [Function.comp_def, ← comp_aeval_apply]
    exact hg j (Finset.mem_univ _)

/-- Original coordinates in the original algebra. -/
def input (k : Type) [Field k] [Algebra k L] (a : σ → L) (j : σ) :
    Algebra.adjoin k (Set.range a) := ⟨a j, Algebra.subset_adjoin (Set.mem_range_self j)⟩

/-- One open in the **original** algebra and one height constant,
before any specialization and without making a choice of embedding. -/
theorem simultaneous [CharZero k] [Algebra.IsAlgebraic ℚ k] [Finite σ]
    (hS : S.FG) (i : Algebra.adjoin k (Set.range a) ≤ S)
    (hs : S ≤ (IntermediateField.adjoin k (Set.range a)).toSubalgebra)
    (he : E.At (S.val ∘ w)) :
    ∃ (d : Algebra.adjoin k (Set.range a)) (C : ℝ), d ≠ 0 ∧ 1 ≤ C ∧
      ∀ {M : Type} [Field M] [Algebra k M] (f : Algebra.adjoin k (Set.range a) →ₐ[k] M),
        f d ≠ 0 → ∃ g : S →ₐ[k] M,
          (∀ r, g (Subalgebra.inclusion i r) = f r) ∧
          (∀ g' : S →ₐ[k] M, (∀ r, g' (Subalgebra.inclusion i r) = f r) → g' = g) ∧
          E.At (g ∘ w) ∧
          (∀ [CharZero M] [Algebra.IsAlgebraic ℚ M],
            1 + affineHeight (g ∘ w) ≤ C * (1 + affineHeight (f ∘ input k a))) := by
  obtain ⟨t, ht, h₁⟩ := guard he
  obtain ⟨v, C, _, hv, hc, h₂⟩ := principal i hs w
  obtain ⟨d, hd, h⟩ := shrink hS i hs (t * v)
    (mul_ne_zero ht (fun h => hv (congrArg S.val h |>.trans (map_zero _))))
  refine ⟨d, C, hd, hc, ?_⟩
  intro M _ _ f hf
  obtain ⟨g, hg, hn, hu⟩ := h f hf
  rw [map_mul, mul_ne_zero_iff] at hn
  refine ⟨g, hg, hu, h₁ g hn.1, ?_⟩
  intro _ _
  have eq : g ∘ original i = f ∘ input k a := funext fun j => hg (input k a j)
  rw [← eq]
  exact h₂ g hn.2

end
end SectionConjecture.LogBound.Specialization
