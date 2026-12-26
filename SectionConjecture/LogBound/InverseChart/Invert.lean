import SectionConjecture.LogBound.InverseChart.Order
import Mathlib.Tactic.LinearCombination

/-!
# Formal reversion at the identity

Trperiod 779–795. For a section having the prescribed linear
part, remove the error in all higher degrees. Use the same order
estimate as in Foundations/MvFormalGroupInverse, now for a general
tuple of power series tangent to the identity.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open MvPowerSeries

variable {J k : Type} [CommRing k]

/-- A contraction on centred tuples has a fixed point, obtained by
reading each coefficient after its total degree many iterations. -/
private theorem fixed (F : (J → MvPowerSeries J k) → J → MvPowerSeries J k)
    (hF : ∀ x, (∀ i, constantCoeff (x i) = 0) → ∀ i, constantCoeff (F x i) = 0)
    (h : ∀ x y, (∀ i, constantCoeff (x i) = 0) → (∀ i, constantCoeff (y i) = 0) →
      ∀ m : ℕ, (∀ i, (m : ℕ∞) + 1 ≤ (x i - y i).order) →
        ∀ i, (m : ℕ∞) + 2 ≤ (F x i - F y i).order) :
    ∃ x, (∀ i, constantCoeff (x i) = 0) ∧ F x = x := by
  let z (n : ℕ) := F^[n] 0
  have step (n : ℕ) : z (n+1) = F (z n) := Function.iterate_succ_apply' ..
  have hz (n : ℕ) : ∀ i, constantCoeff (z n i) = 0 := by
    induction n with
    | zero => simp [z]
    | succ n ih => rw [step]; exact hF _ ih
  have near (n : ℕ) : ∀ i, (n : ℕ∞) + 1 ≤ (z (n+1) i - z n i).order := by
    induction n with
    | zero => intro i; simp [one_le_order_iff_constCoeff_eq_zero, hz]
    | succ n ih =>
      have hn := h _ _ (hz (n+1)) (hz n) n ih
      rw [← step, ← step] at hn
      simpa only [Nat.cast_succ, add_assoc, one_add_one_eq_two] using hn
  have stable {m n : ℕ} (hm : m ≤ n) (i : J) {d : J →₀ ℕ} (hd : d.degree ≤ m) :
      coeff d (z n i) = coeff d (z m i) := by
    induction n, hm using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [← ih, ← sub_eq_zero, ← map_sub]
      apply coeff_of_lt_order
      refine lt_of_lt_of_le ?_ (near n i)
      exact_mod_cast Nat.lt_succ_of_le (hd.trans hn)
  let x : J → MvPowerSeries J k := fun i d => coeff d (z d.degree i)
  have hx (m : ℕ) (i : J) : (m : ℕ∞) + 1 ≤ (x i - z m i).order := by
    refine le_order fun d hd => ?_
    have hd' : d.degree < m + 1 := by exact_mod_cast hd
    rw [map_sub, sub_eq_zero]
    exact (stable (Nat.lt_succ_iff.mp hd') i le_rfl).symm
  have hx₀ (i : J) : constantCoeff (x i) = 0 := by
    simpa [one_le_order_iff_constCoeff_eq_zero, hz] using hx 0 i
  refine ⟨x, hx₀, funext fun i => sub_eq_zero.mp ?_⟩
  rw [← order_eq_top_iff, ENat.eq_top_iff_forall_ge]
  intro n
  have hn := h _ _ hx₀ (hz n) n (hx n) i
  rw [← step] at hn
  rw [show F x i - x i = (F x i - z (n+1) i) + -(x i - z (n+1) i) by ring]
  refine le_trans (le_min (le_trans le_self_add hn) ?_) min_order_le_add
  rw [order_neg]
  exact le_trans (le_trans (by simp) le_self_add) (hx (n+1) i)

/-- Right inverse by power series substitution for a tuple tangent to the identity. -/
theorem revert_series [Finite J] (f : J → MvPowerSeries J k)
    (hf : ∀ i, 2 ≤ (f i - X i).order) :
    ∃ x : J → MvPowerSeries J k, (∀ i, constantCoeff (x i) = 0) ∧
      ∀ i, subst x (f i) = X i := by
  let F (x : J → MvPowerSeries J k) (i : J) := X i - subst x (f i - X i)
  have hF (x : J → MvPowerSeries J k) (hx : ∀ i, constantCoeff (x i) = 0) (i : J) :
      constantCoeff (F x i) = 0 := by
    unfold F
    rw [map_sub, constantCoeff_X, closed_point hx,
      one_le_order_iff_constCoeff_eq_zero.mp ((show 1 ≤ (2 : ℕ∞) by decide).trans (hf i)),
      sub_zero]
  suffices ∃ x, (∀ i, constantCoeff (x i) = 0) ∧ F x = x by
    obtain ⟨x, hx, h⟩ := this
    refine ⟨x, hx, fun i => ?_⟩
    have h' := congrFun h i
    have hs := hasSubst_of_constantCoeff_zero hx
    unfold F at h'
    rw [subst_sub hs, subst_X hs] at h'
    linear_combination -h'
  apply fixed F hF
  intro x y hx hy m hxy i
  have h := order_add_le_order_subst_sub_subst (hasSubst_of_constantCoeff_zero hx)
    (hasSubst_of_constantCoeff_zero hy)
    (fun i => one_le_order_iff_constCoeff_eq_zero.mpr (hx i))
    (fun i => one_le_order_iff_constCoeff_eq_zero.mpr (hy i)) hxy (f i - X i)
  rw [show F x i - F y i = -(subst x (f i - X i) - subst y (f i - X i)) by unfold F; ring,
    order_neg, add_comm]
  exact le_trans (add_le_add_left (hf i) _) h

end
end SectionConjecture.LogBound.InverseChart
