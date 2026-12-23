import SectionConjecture.LogBound.Realization.Lifts

/-!
# Repeating lift measurements over markings and windows

Theorem 19.1 (`thm:pair5`), §19.1 and §23.8. A geometric
quantity attached to a lift is repeated at every marking and
every frequency window over that lift. Different places can
order the lifts differently.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Realization

noncomputable section

open Flags MeasuredFlags
open scoped Classical

namespace Lifts

attribute [local instance] Lifts.finite

variable {h d i n : ℕ} {D : Lifts h d}

/-- The frequency of each lift on the uniform index set agrees
with the original law. -/
structure Repetition (D : Lifts h d) (i n : ℕ) where
  index : Fin n → D.Γ i
  frequency : ∀ a, ((Finset.univ.filter fun b => index b = a).card : ℝ) * (n : ℝ)⁻¹ =
    D.law.weight i a

namespace Repetition

/-- A different ordering of this index set has no effect on the
frequencies, in particular after matching the two lists. -/
def reindex (r : D.Repetition i n) (e : Equiv.Perm (Fin n)) : D.Repetition i n where
  index := r.index ∘ e
  frequency a := by
    rw [← r.frequency]
    congr 2
    exact Finset.card_bij (fun b _ => e b)
      (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
      (fun _ _ _ _ h => e.injective h) fun b hb =>
        ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
            (Finset.mem_filter.mp hb).2⟩, e.apply_symm_apply _⟩

/-- Recover a full mean from individual squared distances on the
uniform list. No independence of marking and window is needed. -/
theorem mean (r : D.Repetition i n) (f : Fin n → ℝ) (k : MeasuredFlags.Coordinates h d)
    (hf : ∀ j, f j ^ 2 = D.x i (r.index j) k) :
    meanSq f = D.law.mean D.x i k := by
  rw [meanSq, ← Finset.sum_fiberwise _ r.index, Population.mean]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = ∑ _b ∈ Finset.univ.filter (fun b => r.index b = a), (n : ℝ)⁻¹ * D.x i a k := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [hf, (Finset.mem_filter.mp hb).2]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, r.frequency]

/-- Equal numbers of markings and windows above each lift give
exactly the uniform law, with no residual factor of the degree. -/
def of_uniform (hn : 0 < n) (ρ : Fin n → D.Γ i)
    (hu : ∀ a, D.law.weight i a = (Fintype.card (D.Γ i) : ℝ)⁻¹)
    {m : ℕ} (hm : ∀ a, (Finset.univ.filter fun b => ρ b = a).card = m) :
    D.Repetition i n where
  index := ρ
  frequency a := by
    have h : n = Fintype.card (D.Γ i) * m := by
      have e := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
        (t := Finset.univ) (f := ρ) fun _ _ => Finset.mem_univ _
      simpa only [hm, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
        smul_eq_mul] using e
    have hm' : (m : ℝ) ≠ 0 := by
      exact_mod_cast right_ne_zero_of_mul (h ▸ hn.ne')
    rw [hm, hu, h, Nat.cast_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hm', one_mul]

end Repetition
end Lifts

end
end SectionConjecture.LogBound.Realization
