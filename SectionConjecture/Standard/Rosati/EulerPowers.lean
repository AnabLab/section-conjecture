import StacksFrontier.RingTheory.HilbertFunction.Numerical
import SectionConjecture.Standard.TateDegree
import SectionConjecture.Standard.PolarizationTranslation
import SectionConjecture.Standard.Rosati.EulerPolynomial
import SectionConjecture.Standard.Rosati.EulerGrowth

/-!
# Euler characteristics of ample powers on an abelian variety

The polarization degree formula determines the square of the Euler characteristic.
Polynomiality and positivity for high powers determine its sign. This gives the scaling
used in the Rosati positivity argument of Milne, *Abelian Varieties*, Theorem 17.3,
for the real homomorphism calculus in §2 of *The Abelian Zilber–Pink Conjecture*.
-/

open CategoryTheory AlgebraicGeometry Filter Polynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD

namespace SectionConjecture.Standard.Rosati

/-- Eventual positivity fixes the sign in the square formula for Euler characteristics. -/
private theorem euler_powers_of_sq {k : Type} [Field k] {X : Scheme.{0}} [Nonempty X]
    (π : X ⟶ Sp k) [IsProper π] (L : X.Line) (hL : L.IsAmple) (d : ℕ)
    (hsq : ∀ n : ℕ, 0 < n → (L ^ n).euler π ^ 2 = ((n : ℤ) ^ d * L.euler π) ^ 2) :
    0 < L.euler π ∧ ∀ m : ℕ, 0 < m → ((L ^ m).euler π : ℚ) = (m : ℚ) ^ d * (L.euler π : ℚ) := by
  obtain ⟨Q, hQ⟩ := exists_twist_euler_polynomial π 1 L
  simp only [one_mul] at hQ
  have hp := eventually_pos_euler_twist π L 1 hL
  simp only [mul_one] at hp
  have he : Q = Polynomial.X ^ d * C (↑|L.euler π| : ℚ) := by
    apply Polynomial.eq_of_eventually_eval_natCast_eq
    filter_upwards [hp, eventually_gt_atTop 0] with n hpos hn
    rw [hQ, eval_mul, eval_pow, eval_X, eval_C]
    have h := (sq_eq_sq_iff_abs_eq_abs _ _).mp (hsq n hn)
    rw [abs_of_pos hpos, abs_mul, abs_of_nonneg (show 0 ≤ (n : ℤ) ^ d by positivity)] at h
    exact_mod_cast h
  have h₁ := hQ 1
  rw [he, eval_mul, eval_pow, eval_X, eval_C, Nat.cast_one, one_pow, one_mul, pow_one] at h₁
  rw [h₁] at he
  have hpow (m : ℕ) : ((L ^ m).euler π : ℚ) = (m : ℚ) ^ d * (L.euler π : ℚ) := by
    rw [← hQ, he, eval_mul, eval_pow, eval_X, eval_C]
  refine ⟨?_, fun m _ => hpow m⟩
  obtain ⟨m, hm, hpos⟩ := ((eventually_gt_atTop 0).and hp).exists
  have h : (0 : ℚ) < ((L ^ m).euler π : ℚ) := by exact_mod_cast hpos
  rw [hpow, mul_pos_iff_of_pos_left (show 0 < (m : ℚ) ^ d by positivity)] at h
  exact_mod_cast h

/-- Pass to a positive tensor power before using any Euler characteristic
formula. The associated homomorphism is multiplication followed by the
original polarization, and the Tate determinant gives its degree. -/
theorem polar_power {k : Type} [Field k] [IsAlgClosed k] {A D : AGp (Sp k)} {P : AGp.Bi A D}
    (hP : AGp.IsDual A D P) (L : A.alg.X.Line) {l : A ⟶ D} (hi : AGp.Isogeny l)
    (hl : AGp.PolarEquation P (A.alg.X.pic L) l)
    {d : ℕ} (hd : ∀ x, A.alg.π.rdim x = d) (n : ℕ) (hn : 0 < n) :
    AGp.Isogeny ((n : A.End) ≫ l) ∧
      AGp.PolarEquation P (A.alg.X.pic (L ^ n)) ((n : A.End) ≫ l) ∧
      ((n : A.End) ≫ l).degree = n ^ (2 * d) * l.degree := by
  have hA := hP.left
  have hln : AGp.PolarEquation P (A.alg.X.pic (L ^ n)) ((n : A.End) ≫ l) := by
    intro X s x y
    rw [AGp.end_natCast, Sec.map_comp, Sec.map_nsmulHom, Sec.map_id, map_nsmul,
      hP.bi.nsmul_right, hl, Scheme.pic_pow]
    simp only [map_nsmul, smul_sub]
  have hn' : AGp.Isogeny (n : A.End) := by
    rw [AGp.end_natCast]
    exact AGp.DualTheory.mul hA n hn.ne'
  obtain ⟨ℓ, _, hℓ⟩ := FFPoly.exists_ell k
  have hmul := TateDegree.degree_natCast hℓ hA hd n hn'
  refine ⟨hn'.comp hi, hln, ?_⟩
  rw [AGp.IsogenyTheory.degree_comp hA hA hP.right hn' hi, hmul]

/-- The Euler characteristic of an ample line bundle is positive and scales with the
dimension under tensor powers. It suffices to know the square formula up to a
constant depending only on the chosen dual pair. -/
theorem euler_powers_of_scaled_degree {k : Type} [Field k] [IsAlgClosed k] {A : AGp (Sp k)} (hA : A.AbVar)
    {d : ℕ} (hd : ∀ x, A.alg.π.rdim x = d)
    (hdeg : ∀ {D : AGp (Sp k)} {P : AGp.Bi A D}, AGp.IsDual A D P →
      ∃ c : ℤ, ∀ (L : A.alg.X.Line), L.IsAmple → ∀ (l : A ⟶ D), AGp.PolarEquation P (A.alg.X.pic L) l →
        (l.degree : ℤ) * c = (L.euler A.alg.π) ^ 2)
    (L : A.alg.X.Line) (hL : L.IsAmple) :
    0 < L.euler A.alg.π ∧ ∀ m : ℕ, 0 < m →
      ((L ^ m).euler A.alg.π : ℚ) = (m : ℚ) ^ d * (L.euler A.alg.π : ℚ) := by
  have := hA.proper
  have := hA.toGood.geomIntegral
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.alg.π
  apply euler_powers_of_sq A.alg.π L hL d
  intro n hn
  obtain ⟨D, P, l, hP, -, hl⟩ := Theta.exists_polar hA (A.alg.X.pic L)
  have hi := AGp.IsogenyTheory.of_finite hP.left hP.right l
    (hl.finite hP.bi hP.left hL) (AGp.DualTheory.dim hP).le
  obtain ⟨-, hln, hmul⟩ := polar_power hP L hi hl hd n hn
  obtain ⟨c, hc⟩ := hdeg hP
  rw [← hc _ (hL.pow hn) _ hln, hmul, Nat.cast_mul, Nat.cast_pow, mul_assoc,
    hc L hL l hl, mul_pow, ← pow_mul, Nat.mul_comm d 2]

/-- The Euler characteristic of an ample line bundle is positive and scales with the
dimension under tensor powers, given Milne, *Abelian Varieties*, Theorem 13.3(a). -/
theorem euler_powers {k : Type} [Field k] [IsAlgClosed k] {A : AGp (Sp k)} (hA : A.AbVar)
    {d : ℕ} (hd : ∀ x, A.alg.π.rdim x = d)
    (hdeg : ∀ {D : AGp (Sp k)} {P : AGp.Bi A D}, AGp.IsDual A D P →
      ∀ (L : A.alg.X.Line), L.IsAmple → ∀ (l : A ⟶ D), AGp.PolarEquation P (A.alg.X.pic L) l →
        (l.degree : ℤ) = (L.euler A.alg.π) ^ 2)
    (L : A.alg.X.Line) (hL : L.IsAmple) :
    0 < L.euler A.alg.π ∧ ∀ m : ℕ, 0 < m →
      ((L ^ m).euler A.alg.π : ℚ) = (m : ℚ) ^ d * (L.euler A.alg.π : ℚ) := by
  apply euler_powers_of_scaled_degree hA hd _ L hL
  intro D P hP
  exact ⟨1, fun M hM l hl => (mul_one _).trans (hdeg hP M hM l hl)⟩

end SectionConjecture.Standard.Rosati
