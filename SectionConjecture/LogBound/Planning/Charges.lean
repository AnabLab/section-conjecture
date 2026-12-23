import SectionConjecture.LogBound.Signed.Mesh
import SectionConjecture.LogBound.RowMean.Event

/-!
# Registering the actual signed errors on the arithmetic list

Lemma 22.4 (`lem:fixed5`) and §§23.5, 23.7–23.8.
Compare each summand against a single entry evaluated on
the same sample. Use five summands after restoring the
pivot factor. No sum over individual windows is used.
-/

namespace SectionConjecture.LogBound.Planning

noncomputable section

open Flags Volume
variable {n m : ℕ} {w A : ℝ} {v : Fin m → ℝ}

/-- The entry already excludes this sample or dominates the
error in units of one fifth of the allowance. Exact zeros can
be omitted from the finite list. -/
def Charged (v : Fin m → ℝ) (w A e : ℝ) : Prop :=
  e = 0 ∨ ∃ i, 1 ≤ v i ∨ 5 * w * e ≤ A * v i

/-- A matched test also registers its own good-place condition. -/
theorem Charged.matched {Ω : Type*} {M : Set Ω} {f : Ω → ℝ} {Z : ℝ} {z : Ω}
    (i : Fin m) (hi : v i = RowMean.cost M f Z z)
    (hZ : 5 * w ≤ A * Z) (hf : 0 ≤ f z) : Charged v w A (f z) := by
  refine Or.inr ⟨i, ?_⟩
  rw [hi]
  by_cases h : z ∈ M
  · right
    simpa only [RowMean.cost, Set.indicator_of_mem h, Set.indicator_of_notMem
      (show z ∉ Mᶜ from not_not.mpr h), zero_add, mul_assoc] using
      mul_le_mul_of_nonneg_right hZ hf
  · left
    simp [RowMean.cost, h]

/-- A deterministic upper bound can pay for an error without
observing the specialization that gives rise to it. -/
theorem Charged.upper {e q Z : ℝ} (i : Fin m) (hi : v i = Z * q)
    (hZ : 5 * w ≤ A * Z) (hw : 0 < w) (hq : 0 ≤ q) (he : e ≤ q) :
    Charged v w A e := by
  refine Or.inr ⟨i, Or.inr ?_⟩
  rw [hi, ← mul_assoc A]
  exact mul_le_mul_of_nonneg_left he (by positivity) |>.trans
    (mul_le_mul_of_nonneg_right hZ hq)

/-- Use success of the sampled test only here. -/
theorem Charged.small {e : ℝ} (h : Charged v w A e) (hA : 0 < A)
    (hv : ∀ i, v i < 1) : w * e ≤ A / 5 := by
  rcases h with rfl | ⟨i, hi | hi⟩
  · rw [mul_zero]
    positivity
  · exact ((hv i).not_ge hi).elim
  · have ht := hi.trans (mul_le_of_le_one_right hA.le (hv i).le)
    linarith only [ht]

/-- The arc uses the upper positive error at p, the complex
matched error, the loss of the *mean* internal volume, and
the two matched internal errors against the same F. -/
def Entries (b : Signed.Block n) (Rp Rc : ℝ) (a : Test) (P : ℝ → Prop) : Prop :=
  let z := b.read Rp Rc b.receiver.plus
  let y := score Rc b.internal
  if a = .H then
    P (max (z.pPlus - b.E) 0) ∧ P |z.cPlus - b.E| ∧ P (max (z.cMinus - y) 0) ∧
      P |y - b.F| ∧ P |z.pMinus - b.F|
  else
    P |z.pPlus - b.E| ∧ P |z.cPlus - b.E| ∧ P |z.pMinus - b.F| ∧ P |z.cMinus - b.F|

/-- Obtain the budget at one threshold, for one order of operands. -/
theorem Entries.le {b : Signed.Block n} {Rp Rc : ℝ} {a : Test}
    (h : Entries b Rp Rc a (Charged v w A)) (hA : 0 < A) (hv : ∀ i, v i < 1) :
    w * b.error Rp Rc a ≤ A := by
  have hs := fun {e : ℝ} (he : Charged v w A e) => he.small hA hv
  simp only [Entries, Signed.Block.error] at h ⊢
  split_ifs at h ⊢
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
    unfold Signed.Means.arc
    linarith only [hs h₁, hs h₂, hs h₃, hs h₄, hs h₅]
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    unfold Signed.Means.common
    linarith only [hA, hs h₁, hs h₂, hs h₃, hs h₄]

end
end SectionConjecture.LogBound.Planning
