import SectionConjecture.LogBound.JointPlan.Programs

/-!
# Reading an endpoint on the full population

Equation (21.4), §§21.4 and 23.8. A change of order or a
constant number of repetitions per entry has no price. The
test is still made on the actual phase of the original list.
-/

namespace SectionConjecture.LogBound.OperandTests

noncomputable section

open Filter Topology Flags Volume Sampling Construction Planning JointPlan

variable {l n m d : ℕ} {C : ComplexList d} {w : UnitAddTorus (Fin d)}
  {σ : ℝ}

/-- A finite repetition with exactly the original distribution. -/
structure Repetition (n m : ℕ) where
  label : Fin n → Fin m
  weight : ∀ a, ((Finset.univ.filter fun b => label b = a).card : ℝ) * (n : ℝ)⁻¹ =
    (m : ℝ)⁻¹

/-- The same bound works after relabelling by any bijection. -/
def bijection (e : Fin n ≃ Fin m) : Repetition n m where
  label := e
  weight a := by
    have h : Finset.univ.filter (fun b => e b = a) = {e.symm a} := by
      ext b
      simp [e.eq_symm_apply]
    have hn : n = m := by simpa using Fintype.card_congr e
    simp [h, hn]

variable (u : Repetition n m)

/-- An upper estimate averaged over the original population.
There is no product hypothesis on labels, markings or windows. -/
theorem Repetition.bound {f : Fin n → ℝ} {g : Fin m → ℝ}
    (h : ∀ i, (f i) ^ 2 ≤ (g (u.label i)) ^ 2) : meanSq f ≤ meanSq g := by
  unfold meanSq
  rw [← Finset.sum_fiberwise _ u.label]
  refine Finset.sum_le_sum fun a _ => ?_
  calc
    _ ≤ ∑ _b ∈ Finset.univ.filter (fun b => u.label b = a), (n : ℝ)⁻¹ * (g a) ^ 2 := by
      refine Finset.sum_le_sum fun b hb => ?_
      rw [← (Finset.mem_filter.mp hb).2]
      exact mul_le_mul_of_nonneg_left (h b) (by positivity)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, u.weight]

/-- Assign the actual endpoint error to a listed window test
at this phase. A point fixed by the transport is free. -/
def Listed (C : ComplexList d) (w : UnitAddTorus (Fin d))
    (σ : ℝ) (e : Fin n → ℝ) : Prop :=
  e = 0 ∨ ∃ j, C.allowance j ≤ σ ∧ ∃ u : Repetition n (C.n j),
    ∀ i, (e i) ^ 2 ≤ ((C.windows j).error w (u.label i)) ^ 2

/-- Compare the full mean at this angle with the listed one. -/
theorem Listed.reference {e : Fin n → ℝ} (h : Listed C w σ e) :
    Planning.Reference C w σ e := by
  rcases h with hx | ⟨j, hj, v, hv⟩
  · exact Or.inl hx
  · exact Or.inr ⟨j, hj, v.bound hv⟩

/-- A list with a constant number of copies over each index
has the required probability weights. -/
def copies (hn : 0 < n) (ρ : Fin n → Fin m) {t : ℕ}
    (ht : ∀ a, (Finset.univ.filter fun b => ρ b = a).card = t) : Repetition n m where
  label := ρ
  weight a := by
    have he : n = m * t := by
      have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
        (t := Finset.univ) (f := ρ) fun _ _ => Finset.mem_univ _
      simpa only [ht, Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul] using h
    have hp : (t : ℝ) ≠ 0 := by
      exact_mod_cast (show t ≠ 0 from fun h => by simp [h] at he; omega)
    rw [ht, show (n : ℝ) = m * (t : ℝ) by exact_mod_cast he, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ hp, one_mul]

end
end SectionConjecture.LogBound.OperandTests
