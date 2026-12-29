import Mathlib.RingTheory.Valuation.IsTrivialOn
import StacksFrontier.RingTheory.DiscreteValuationRing.ArtinSchreier.RamificationCases
import SectionConjecture.Phase2.NodeAnnulusPoints

/-!
# Horizontal orders from the norm on the double cover

The curve of §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*
(6 October 2026) is quadratic over the line with coordinate `z`. If the norm
of a function is an `m`-th power and is coprime to the trace, then away from
infinity the two factors cannot vanish at the same point. A degree bound
on the trace controls both orders above infinity.
-/

namespace SectionConjecture.Phase2.NodeAnnulus

open Polynomial
open scoped IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

private theorem root_le {V : ValuationSubring L} {x y : L} {a : V.ValueGroup}
    (hs : V.valuation (x + y) ≤ a) (hp : V.valuation (x * y) ≤ a ^ 2) :
    V.valuation x ≤ a := by
  by_contra! h
  have hy : V.valuation y < V.valuation x := by
    by_contra! h'
    rw [map_mul] at hp
    exact (pow_lt_pow_left₀ h zero_le two_ne_zero).not_ge
      ((sq (V.valuation x)).trans_le ((mul_le_mul_of_nonneg_left h' zero_le).trans hp))
  exact h.not_ge ((V.valuation.map_add_eq_of_lt_left hy).symm.trans_le hs)

private theorem factor_at_finite {V : ValuationSubring L} {x y z : L} {S H : K[X]} {m : ℕ}
    (hc : ∀ c : K, V.valuation (algebraMap K L c) ≤ 1) (hz : V.valuation z ≤ 1)
    (hs : x + y = aeval z S) (hp : x * y = (aeval z H) ^ m) (hcop : IsCoprime S H) :
    V.valuation x = 1 ∨ V.valuation x = V.valuation (aeval z H) ^ m := by
  have hb (P : K[X]) := IsDiscreteValuationRing.valuation_aeval_le_one V.valuation hc P z hz
  have hs' : V.valuation (x + y) ≤ 1 := by rw [hs]; exact hb S
  have hp' : V.valuation (x * y) ≤ 1 ^ 2 := by
    rw [hp, map_pow, one_pow]
    exact pow_le_one₀ zero_le (hb H)
  have hx := root_le hs' hp'
  have hy := root_le (V := V) (x := y) (y := x) (a := 1) (by rwa [add_comm]) (by rwa [mul_comm])
  rcases hx.eq_or_lt with he | hx
  · exact .inl he
  rcases hy.eq_or_lt with he | hy
  · right
    rw [← map_pow, ← hp, map_mul, he, mul_one]
  exfalso
  have hS : V.valuation (aeval z S) < 1 := by
    rw [← hs]; exact V.valuation.map_add_lt hx hy
  have hH : V.valuation (aeval z H) < 1 := by
    apply lt_of_pow_lt_pow_left₀ m zero_le
    rw [← map_pow, ← hp, map_mul, one_pow]
    exact (mul_le_of_le_one_right zero_le hy.le).trans_lt hx
  obtain ⟨a, b, hab⟩ := hcop
  have h : V.valuation (aeval z a * aeval z S + aeval z b * aeval z H) < 1 := by
    apply V.valuation.map_add_lt
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (hb a)).trans_lt hS
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (hb b)).trans_lt hH
  rw [← map_mul, ← map_mul, ← map_add, hab, map_one, map_one] at h
  exact lt_irrefl _ h

private theorem factor_at_infinity {V : ValuationSubring L} {x y z : L} {S H : K[X]}
    {d m : ℕ} (hc : ∀ c : K, V.valuation (algebraMap K L c) ≤ 1) (hz : 1 < V.valuation z)
    (hs : x + y = aeval z S) (hp : x * y = (aeval z H) ^ m) (hS : S.natDegree ≤ d * m)
    (hH : H.natDegree = 2 * d) (h0 : H ≠ 0) :
    V.valuation x = (V.valuation z ^ d) ^ m := by
  have : V.valuation.IsTrivialOn K := .of_le_one _ hc
  have he (P : K[X]) (hP : P ≠ 0) : V.valuation (aeval z P) = V.valuation z ^ P.natDegree :=
    valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X z hz hP
  let a := (V.valuation z ^ d) ^ m
  have hs' : V.valuation (x + y) ≤ a := by
    rw [hs]
    by_cases h : S = 0
    · rw [h, map_zero, map_zero]; exact zero_le
    rw [he S h, show a = V.valuation z ^ (d * m) from (pow_mul _ _ _).symm]
    exact pow_le_pow_right₀ hz.le hS
  have hp' : V.valuation (x * y) = a ^ 2 := by
    rw [hp, map_pow, he H h0, hH, Nat.mul_comm, pow_mul, ← pow_mul, Nat.mul_comm 2, pow_mul]
  have hx := root_le hs' hp'.le
  have hy := root_le (V := V) (x := y) (y := x) (a := a) (by rwa [add_comm])
    (by rw [mul_comm, hp'])
  refine le_antisymm hx (le_of_not_gt fun h ↦ ?_)
  have ha : 0 < a := zero_le.trans_lt h
  rw [map_mul, sq] at hp'
  exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h hy zero_le ha).ne hp'

/-- A norm which is a perfect power and a trace coprime to it control the orders
of a function on the cyclic cover (§5, `prop:arbitrary-roots`). The degrees refer
to the projection to the `z`-line. The field containing the two coordinates
therefore already supplies every horizontal root of a value. -/
theorem horizontal_power_of_norm {W V : ValuationSubring L} {t z : L} {α η : K}
    {ℓ m d : ℕ} (D : IsCyclicCover W t z α η ℓ)
    (hc : ∀ c : K, algebraMap K L c ∈ V)
    {P B H : K[X]}
    (hnorm : P * (P + (1 + X ^ ℓ) * B) + C α * X ^ ℓ * B ^ 2 = H ^ m)
    (hcop : IsCoprime (P + (P + (1 + X ^ ℓ) * B)) H)
    (hd : (P + (P + (1 + X ^ ℓ) * B)).natDegree ≤ d * m)
    (hH : H.natDegree = 2 * d) (h0 : H ≠ 0) :
    ∃ b ∈ K⟮t⟯⟮z⟯, V.valuation (aeval z P + t * aeval z B) = V.valuation b ^ m := by
  let S := P + (P + (1 + X ^ ℓ) * B)
  let x := aeval z P + t * aeval z B
  let y := aeval z P + (1 + z ^ ℓ - t) * aeval z B
  have hs : x + y = aeval z S := by
    simp only [S, x, y, map_add, map_mul, map_one, map_pow, aeval_X]
    ring
  have hp : x * y = (aeval z H) ^ m := by
    have ht := (eq_div_iff (D.t_ne α)).mp D.pow_eq
    rw [← map_pow, ← hnorm]
    simp only [x, y, map_add, map_mul, map_one, map_pow, aeval_X, aeval_C]
    linear_combination (aeval z B) ^ 2 * ht
  have hconst (c : K) := (V.valuation_le_one_iff _).mpr (hc c)
  have hz' : z ∈ K⟮t⟯⟮z⟯ := IntermediateField.mem_adjoin_simple_self _ _
  rcases le_or_gt (V.valuation z) 1 with hz | hz
  · rcases factor_at_finite hconst hz hs hp hcop with h | h
    · exact ⟨1, one_mem _, by rw [map_one, one_pow]; exact h⟩
    have hmem : aeval z H ∈ K⟮t⟯⟮z⟯ := by
      let Z := (K⟮t⟯⟮z⟯).restrictScalars K
      exact (show Algebra.adjoin K {z} ≤ Z.toSubalgebra from
        Algebra.adjoin_le (Set.singleton_subset_iff.mpr hz')) (aeval_mem_adjoin_singleton K z)
    exact ⟨_, hmem, h⟩
  · refine ⟨z ^ d, pow_mem hz' _, ?_⟩
    rw [map_pow]
    exact factor_at_infinity hconst hz hs hp hd hH h0

end SectionConjecture.Phase2.NodeAnnulus
