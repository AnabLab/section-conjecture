import SectionConjecture.LogBound.PriceRows.StrikeMesh
import SectionConjecture.LogBound.Scales.Rounding

/-!
# Receiver levels fixed before the cloud

Section 23.8, trperiod 972–979. List the weights of every retained
receiver exponent at the packet scale. Neither the number of replicas
nor the charge at any particular cloud index enters this list.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open RowLaws PriceRows

namespace Scales.Rounded

variable {K : ℕ → ℕ} {α : ℝ} {P : ℕ → Prop} (u : Rounded K α P)
  {J : Type} [Fintype J] (a : J → ℚ) (i : ℕ)

/-- The finite list may repeat weights, for example if two retained
alternatives use the same receiver exponent. -/
def levels (hk : 1 ≤ u.k i) (ordinary privateDim : ℕ) : Parameters where
  Λ := J
  weight j := (u.k i : ℝ) ^ (a j : ℝ)
  positive j := Real.rpow_pos_of_pos (by exact_mod_cast hk) _
  ordinary := ordinary
  privateDim := privateDim

variable {u a i} {hk : 1 ≤ u.k i} {m n : ℕ}

theorem levels_one {l : J} (ha : 0 ≤ a l) :
    1 ≤ (u.levels a i hk m n).weight l :=
  Real.one_le_rpow (by exact_mod_cast hk) (by exact_mod_cast ha)

/-- The retained denominator divides the factorial in the scale. -/
theorem levels_integral {l : J} (ha : 0 ≤ a l) (hd : (a l).den ≤ u.depth i) :
    ∃ N : ℕ, (u.levels a i hk m n).weight l = N := by
  have hn := Rat.num_nonneg.mpr ha
  have hw : (a l : ℝ) = ((a l).num.toNat : ℝ) / (a l).den := by
    rw [Rat.cast_def, ← Int.cast_natCast (a l).num.toNat, Int.toNat_of_nonneg hn]
  change ∃ N : ℕ, (u.k i : ℝ) ^ (a l : ℝ) = N
  rw [hw]
  exact u.integral i _ _ (a l).den_pos hd

/-- Every raw strike is an exact score at every retained level. -/
theorem levels_strike {p : ℕ} {M ε R x : ℝ} (s : StrikeMesh p M ε R) (hx : x ∈ s.mesh.Q)
    {l : J} (ha : 0 ≤ a l) (hd : (a l).den ≤ u.depth i) :
    R * x ∈ scoreGrid p ((u.levels a i hk m n).weight l) :=
  scoreGrid_of_integral (s.exact x hx) ((u.levels a i hk m n).positive l)
    (levels_integral ha hd)

end Scales.Rounded

end
end SectionConjecture.LogBound
