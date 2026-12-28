import SectionConjecture.LogBound.PlaneAnchor.AdjointRank
import Mathlib.Algebra.Polynomial.Roots

/-!
# The zero-residue adjoints on the joining line

The split defining the high columns bounds their degree along the line
just as for the regular columns. This also controls the value at the
tree attachment, which is omitted from the independent waist rows.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open MvPolynomial PlaneAnchor PlaneAnchor.Adjoint

variable {K : Type} [CommRing K] {d : ℕ}

def onJoining : MvPolynomial (Fin 2) K →+* Polynomial K :=
  eval₂Hom Polynomial.C ![Polynomial.X, 0]

def onJoiningHom : MvPolynomial (Fin 3) K →+* Polynomial K :=
  eval₂Hom Polynomial.C ![0, 1, Polynomial.X]

/-- This coefficient condition holds for the homogenization of Y times
the equation of the other component. -/
theorem onJoining_form (a : PlaneEquation.Terms d → K)
    (ha : ∀ t, t.val 0 = 0 → a t = 0) :
    onJoiningHom (PlaneEquation.form a) = 0 := by
  rw [PlaneEquation.form, map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : t.val 0 = 0
  · simp [ha t ht]
  · simp [onJoiningHom, eval₂Hom_monomial, Finsupp.prod_fintype, Fin.prod_univ_three,
      zero_pow ht]

theorem onJoining_dehom (P : MvPolynomial (Fin 3) K) :
    onJoining (dehom P) = onJoiningHom P := by
  have h : (onJoining (K := K)).comp dehom = onJoiningHom := by
    ext i
    · simp [dehom, onJoining, onJoiningHom]
    · fin_cases i <;> simp [dehom, onJoining, onJoiningHom]
  exact DFunLike.congr_fun h _

theorem onJoining_eval (P : MvPolynomial (Fin 2) K) (x : K) :
    (onJoining P).eval x = eval ![x, 0] P := by
  have h : (Polynomial.evalRingHom x).comp onJoining = eval ![x, 0] := by
    ext i
    · simp [onJoining]
    · fin_cases i <;> simp [onJoining]
  exact DFunLike.congr_fun h _

private theorem joining_bound {P : MvPolynomial (Fin 3) K} (hP : P.IsHomogeneous d) :
    (onJoiningHom P).natDegree ≤ d := by
  rw [P.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
  have h : e.degree = d := (hP.degree_eq_sum_deg_support he).symm
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at h
  by_cases hz : e 0 = 0
  · simp [onJoiningHom, eval₂Hom_monomial, Finsupp.prod_fintype, Fin.prod_univ_three, hz]
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · simp [onJoiningHom, eval₂Hom_monomial, Finsupp.prod_fintype, Fin.prod_univ_three, zero_pow hz]

variable {F : MvPolynomial (Fin 3) K}

theorem joining_high {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (N : Numerators F d a b) (line : onJoiningHom F = 0) :
    (onJoiningHom N.L).natDegree ≤ d - 3 := by
  have h := congrArg onJoiningHom N.split
  have x₀ : onJoiningHom (K := K) (X 0) = 0 := by simp [onJoiningHom]
  have x₁ : onJoiningHom (K := K) (X 1) = 1 := by simp [onJoiningHom]
  have x₂ : onJoiningHom (K := K) (X 2) = Polynomial.X := by simp [onJoiningHom]
  simp only [map_sub, map_add, map_mul, map_pow, line, x₀, x₁, x₂,
    zero_pow (show a + b - 1 ≠ 0 by omega), zero_mul, sub_zero, one_pow, one_mul] at h
  have eq : Polynomial.X ^ (a + 1) * onJoiningHom N.L = -onJoiningHom N.R :=
    eq_neg_of_add_eq_zero_left h.symm
  by_cases hl : onJoiningHom N.L = 0
  · simp [hl]
  nontriviality K
  have ht := congrArg Polynomial.natDegree eq
  rw [Polynomial.natDegree_X_pow_mul _ hl, Polynomial.natDegree_neg] at ht
  have := joining_bound N.hR
  omega

theorem joining_degree (N : Splits F d) (line : onJoiningHom F = 0) (i : FrameLabels d) :
    (onJoining (frameColumn N i)).natDegree ≤ d - 3 := by
  cases i with
  | inl e =>
    have h : e.val 0 + e.val 1 + e.val 2 = d - 3 := by
      rw [← Fin.sum_univ_three (f := fun i => e.val i), ← Finsupp.degree_eq_sum]
      exact e.property
    let m := lowExp (d := d) e
    have hm : m 0 = e.val 2 := rfl
    change (onJoining (monomial m (1 : K))).natDegree ≤ _
    by_cases hz : m 1 = 0
    · simp [onJoining, eval₂Hom_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, hz]
      exact (Polynomial.natDegree_X_pow_le _).trans (by omega)
    · simp [onJoining, eval₂Hom_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, zero_pow hz]
  | inr e =>
    change (onJoining (dehom (-(N e).L))).natDegree ≤ _
    rw [onJoining_dehom, map_neg, Polynomial.natDegree_neg]
    exact joining_high (Nat.succ_pos _) (Nat.succ_pos _) (N e) line

/-- A central combination of the actual frame columns vanishing at all
non-tree attachments vanishes everywhere along the joining line. -/
theorem joining_zero [IsDomain K] (N : Splits F d) (line : onJoiningHom F = 0)
    {J : Type} [Fintype J] (x : J → K) (hx : Function.Injective x)
    (size : d - 3 < Fintype.card J) (c : FrameLabels d → K)
    (zero : ∀ j, eval ![x j, 0] (∑ i, C (c i) * frameColumn N i) = 0) :
    onJoining (∑ i, C (c i) * frameColumn N i) = 0 := by
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
  · intro j
    rw [onJoining_eval]
    exact zero j
  · refine lt_of_le_of_lt ?_ size
    rw [map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    rw [map_mul, show onJoining (C (c i)) = Polynomial.C (c i) by simp [onJoining]]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (joining_degree N line i)

/-- Once the numerator vanishes along the line, its polynomial differential
has zero dx coefficient there, even at the attachments. -/
theorem joining_differential [IsDomain K] {P H A B D : MvPolynomial (Fin 2) K}
    (hH : onJoining H ≠ 0) (hp : onJoining P = 0)
    (rep : P = A * pderiv 1 (X 1 * H) - B * pderiv 0 (X 1 * H) + D * (X 1 * H)) :
    onJoining A = 0 := by
  have hy : onJoining (K := K) (X 1) = 0 := by simp [onJoining]
  rw [rep] at hp
  simp only [pderiv_mul, pderiv_X_self, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    map_add, map_sub, map_mul, hy, zero_mul, one_mul, add_zero, zero_add,
    mul_zero, sub_zero] at hp
  exact (mul_eq_zero.mp hp).resolve_right hH

end SectionConjecture.LogBound.PlaneTest
