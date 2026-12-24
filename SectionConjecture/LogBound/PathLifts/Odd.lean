import SectionConjecture.LogBound.PathLifts.Columns

/-!
# The compatible splitting at an odd torsion point

Lemma 14.1 and §14.1. The splitting lies in the cyclic
group of the translate at every dyadic level.
-/

namespace SectionConjecture.LogBound.PathLifts

noncomputable section

open Marking PathCoordinates
variable {h n N M : ℕ} {A : Type} [AddCommGroup A]

/-- Coprime annihilators detect zero in any abelian group. -/
theorem zero_of_coprime (h : N.Coprime M) {x : A} (hx : N • x = 0) (hy : M • x = 0) :
    x = 0 := by
  have he := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hx)
    (addOrderOf_dvd_of_nsmul_eq_zero hy)
  rw [h.gcd_eq_one] at he
  simpa only [one_smul] using addOrderOf_dvd_iff_nsmul_eq_zero.mp he

/-- The division in the cyclic group of the original odd
torsion point. The coefficient is fixed for the entire group. -/
def split (M N : ℕ) (x : A) := N.gcdA M • x

/-- At a coprime level this point is an M-torsion
division of the prescribed point. -/
theorem split_spec (h : N.Coprime M) {x : A} (hx : M • x = 0) :
    N • split M N x = x ∧ M • split M N x = 0 := by
  have e := Nat.gcd_eq_gcd_ab N M
  rw [h.gcd_eq_one, Nat.cast_one] at e
  constructor
  · have hs := congrArg (fun z : ℤ => z • x) e.symm
    simp only [add_smul, mul_smul, natCast_zsmul, one_smul] at hs
    rwa [smul_comm M, hx, smul_zero, add_zero] at hs
  · rw [split, smul_comm, hx, smul_zero]

/-- No other choice of division can stay in the odd torsion
subgroup of this order. -/
theorem split_unique (h : N.Coprime M) {x y : A} (hy : N • y = x) (ht : M • y = 0) :
    y = split M N x := by
  have hs := split_spec h (show M • x = 0 by rw [← hy, smul_comm, ht, smul_zero])
  apply sub_eq_zero.mp
  exact zero_of_coprime h (by rw [smul_sub, hy, hs.1, sub_self])
    (by rw [smul_sub, ht, hs.2, sub_self])

/-- All dyadic markings of an odd torsion point are
compatible, including the root on the coarser layer. -/
theorem split_compatible (hm : Odd M) {x : A} (hx : M • x = 0) (k m : ℕ) :
    (2 ^ k : ℕ) • split M (2 ^ (k + m)) x = split M (2 ^ m) x := by
  have hc := Nat.coprime_two_left.mpr hm
  have hl := split_spec (hc.pow_left (k + m)) hx
  have hs := split_spec (hc.pow_left m) hx
  apply sub_eq_zero.mp
  apply zero_of_coprime (hc.pow_left m)
  · rw [smul_sub, ← mul_smul, mul_comm, ← pow_add, hl.1, hs.1, sub_self]
  · rw [smul_sub, smul_comm, hl.2, hs.2, smul_zero, sub_self]

end
end SectionConjecture.LogBound.PathLifts
