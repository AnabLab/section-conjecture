import SectionConjecture.LogBound.Kummer.Dirichlet
import SectionConjecture.LogBound.Kummer.Descent
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

/-!
# A short relation in the saturation

The length can be a rescaled square root of (11.2) (`eq:qform6`).
Only the laws on fixed points matter. The separation condition allows
torsion and requires no global finite generation of the point group.
-/

namespace SectionConjecture.LogBound.Kummer

noncomputable section

variable {Γ M : Type} [Group Γ] [AddCommGroup M]
  {ρ : Γ →* AddMonoid.End M} {P X : M} {a q r : ℕ}

/-- A seminorm on fixed points, normalized so that every fixed point of
length less than one is torsion. Its values elsewhere are irrelevant. -/
structure Length (ρ : Γ →* AddMonoid.End M) where
  val : M → ℝ
  zero : val 0 = 0
  add : ∀ x y : M, (∀ g, ρ g x = x) → (∀ g, ρ g y = y) → val (x + y) ≤ val x + val y
  scale : ∀ x : M, (∀ g, ρ g x = x) → ∀ m : ℤ, val (m • x) = |(m : ℝ)| * val x
  short : ∀ x : M, (∀ g, ρ g x = x) → val x < 1 → ∃ k : ℕ, 0 < k ∧ k • x = 0

namespace Length

variable (H : Length ρ)

theorem sum_le (u : Fin r → M) (hu : ∀ i g, ρ g (u i) = u i) (s : Finset (Fin r)) :
    H.val (∑ i ∈ s, u i) ≤ ∑ i ∈ s, H.val (u i) := by
  induction s using Finset.induction_on with
  | empty => simp [H.zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (H.add _ _ (hu i) ?_).trans (add_le_add le_rfl ih)
    intro g
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => hu j g)

/-- The cell comparison bounds the length of the cleared relation.
The strict inequality comes from the choice of q, even for r = 0. -/
theorem residual {u : Fin r → M} (hu : ∀ i g, ρ g (u i) = u i)
    {T : ℝ} (hT : 0 ≤ T) (hb : ∀ i, H.val (u i) ≤ T)
    (ha : 0 < a) (hq : r * T < (q : ℝ)) {e : Fin r → ℤ}
    (he : ∀ i, (q : ℤ) * |e i| < a) :
    H.val (∑ i, e i • u i) < a := by
  have hp : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  apply lt_of_mul_lt_mul_left _ hp.le
  calc
    _ ≤ (q : ℝ) * ∑ i, H.val (e i • u i) :=
      mul_le_mul_of_nonneg_left (H.sum_le _ (fun i g => by rw [map_zsmul, hu]) _) hp.le
    _ = ∑ i, (q : ℝ) * H.val (e i • u i) := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : Fin r, (a : ℝ) * T := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [H.scale _ (hu i), ← mul_assoc]
      have h : (q : ℝ) * |(e i : ℝ)| ≤ a := by exact_mod_cast (he i).le
      exact (mul_le_mul_of_nonneg_left (hb i) (by positivity : 0 ≤ (q : ℝ) * |(e i : ℝ)|)).trans
        (mul_le_mul_of_nonneg_right h hT)
    _ = ((r : ℝ) * T) * a := by simp [nsmul_eq_mul]; ring
    _ < _ := mul_lt_mul_of_pos_right hq ha'

/-- A small cleared relation identifies a torsion element. -/
theorem torsion (hX : ∀ g, ρ g X = X) (ha : 0 < a) (h : H.val (a • X) < a) :
    ∃ k : ℕ, 0 < k ∧ k • X = 0 := by
  apply H.short X hX
  have ht := H.scale X hX a
  rw [Nat.cast_smul_eq_nsmul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)] at ht
  rw [ht] at h
  exact (mul_lt_mul_iff_right₀ (by exact_mod_cast ha : 0 < (a : ℝ))).mp
    (by rwa [mul_one])

end Length
end
end SectionConjecture.LogBound.Kummer
