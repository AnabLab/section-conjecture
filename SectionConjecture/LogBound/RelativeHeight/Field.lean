import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Germ

/-!
# A subfield of sequences of controlled height

For the height estimate in Lemma 12.2 (`lem:equations`), let the
scale b be one plus the height of the image point. In an ultrapower
of the algebraic numbers, take the elements with height bounded by
a constant times b. The field operations preserve this condition
even when the sequence of scale factors stays bounded.
-/

open Filter Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

namespace SectionConjecture.LogBound.RelativeHeight

noncomputable section

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  {U : Ultrafilter ℕ} {b : ℕ → ℝ}

/-- Logarithmic heights of representatives are O(b) along U. -/
def Controlled (b : ℕ → ℝ) (x : UltraGerm U K) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ x.map height ≤ seqGerm U (fun n => C * b n)

omit [Algebra.IsAlgebraic ℚ K] in
/-- Read the condition on any representative sequence. -/
theorem controlled_iff (x : ℕ → K) :
    Controlled b (seqGerm U x) ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in U, height (x n) ≤ C * b n := by
  unfold Controlled
  exact exists_congr fun C => and_congr_right' (Germ.coe_le (f := fun n => height (x n)))

variable (hb : ∀ n, 1 ≤ b n)

include hb in
omit [Algebra.IsAlgebraic ℚ K] in
/-- Constant sequences are controlled, independently of the scale. -/
theorem constant (U : Ultrafilter ℕ) (a : K) : Controlled b (constGerm U a) :=
  (controlled_iff (fun _ => a)).mpr ⟨height a, height_nonneg a, Eventually.of_forall fun n =>
    le_mul_of_one_le_right (height_nonneg a) (hb n)⟩

namespace Controlled

variable {x y : UltraGerm U K}

include hb in
/-- Only addition needs the fixed archimedean loss. -/
theorem add (hx : Controlled b x) (hy : Controlled b y) : Controlled b (x + y) := by
  induction x, y using Germ.inductionOn₂ with
  | _ x y =>
    obtain ⟨C, hc, ha⟩ := (controlled_iff x).mp hx
    obtain ⟨D, hd, he⟩ := (controlled_iff y).mp hy
    have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
    refine (controlled_iff (x + y)).mpr ⟨log 2 + (C + D), by positivity, ?_⟩
    filter_upwards [ha, he] with n h₁ h₂
    simp only [Pi.add_apply, add_mul]
    exact (height_add_le _ _).trans (add_le_add (le_mul_of_one_le_right hl (hb n))
      (add_le_add h₁ h₂))

/-- Multiplication adds height bounds. -/
theorem mul (hx : Controlled b x) (hy : Controlled b y) : Controlled b (x * y) := by
  induction x, y using Germ.inductionOn₂ with
  | _ x y =>
    obtain ⟨C, hc, ha⟩ := (controlled_iff x).mp hx
    obtain ⟨D, hd, he⟩ := (controlled_iff y).mp hy
    refine (controlled_iff (x * y)).mpr ⟨C + D, by positivity, ?_⟩
    filter_upwards [ha, he] with n h₁ h₂
    rw [Pi.mul_apply, add_mul]
    exact (height_mul_le _ _).trans (add_le_add h₁ h₂)

/-- Negation preserves the height bound. -/
theorem neg (hx : Controlled b x) : Controlled b (-x) := by
  induction x using Germ.inductionOn with
  | _ x =>
    apply (controlled_iff (-x)).mpr
    simpa only [Pi.neg_apply, height_neg] using (controlled_iff x).mp hx

/-- Inversion, with zero sent to zero, preserves the height bound. -/
theorem inv (hx : Controlled b x) : Controlled b x⁻¹ := by
  induction x using Germ.inductionOn with
  | _ x =>
    apply (controlled_iff (x⁻¹)).mpr
    simpa only [Pi.inv_apply, height_inv] using (controlled_iff x).mp hx

end Controlled

/-- The field of elements of controlled height. -/
def field (U : Ultrafilter ℕ) (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {b : ℕ → ℝ} (hb : ∀ n, 1 ≤ b n) : Subfield (UltraGerm U K) where
  carrier := {x | Controlled b x}
  zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using constant hb U (0 : K)
  one_mem' := by simpa only [Set.mem_ofPred_eq, map_one] using constant hb U (1 : K)
  add_mem' := fun hx hy => Controlled.add hb hx hy
  neg_mem' := fun hx => Controlled.neg hx
  mul_mem' := fun hx hy => Controlled.mul hx hy
  inv_mem' := fun _ hx => Controlled.inv hx

end
end SectionConjecture.LogBound.RelativeHeight
