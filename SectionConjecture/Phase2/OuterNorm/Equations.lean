import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-!
# Integral equations for the polynomial norm

In §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*, the
norm on the quadratic projection has the form
`P U + α (J D - 1) B² = H^q`. Put `α = u^q`. At each of the two zeros
of J, divide the equation by `u^q` and its derivative by `u^(q-1)`.
These divisions are formal identities over the coefficient ring. The
resulting equations still control the affine corrections modulo u.
-/

noncomputable section

namespace SectionConjecture.Phase2.OuterNorm

open Polynomial

/-- The five unknown polynomials of the divided norm system. -/
structure Unknowns (A : Type*) [CommRing A] where
  P₁ : A[X]
  B : A[X]
  H₁ : A[X]
  e : A[X]
  c : A[X]

namespace Unknowns

variable {A : Type*} [CommRing A] (f : Unknowns A) (q : ℕ) (u : A) (J D : A[X])

/-- The first factor before specialization. -/
def P : A[X] := J * f.P₁ + C (u ^ (q - 1)) * f.e

/-- The second factor before specialization. -/
def U : A[X] := f.P q u J + J * D * f.B

/-- The proposed root of the norm. -/
def H : A[X] := J * f.H₁ + C u * f.c

/-- The difference of the norm and the proposed q-th power. -/
def normEq : A[X] :=
  f.P q u J * f.U q u J D + C (u ^ q) * ((J * D - 1) * f.B ^ 2) - f.H u J ^ q

/-- Evaluate this polynomial at both roots of J to obtain the divided values. -/
def valueEq : A[X] := C (u ^ (q - 2)) * f.e ^ 2 - f.B ^ 2 - f.c ^ q

/-- Evaluate this polynomial at both roots of J to obtain the divided derivatives. -/
def slopeEq : A[X] :=
  f.e * derivative (f.P q u J + f.U q u J D) +
    C u * derivative ((J * D - 1) * f.B ^ 2) -
    C (q : A) * f.c ^ (q - 1) * derivative (f.H u J)

/-- The original equation at a node is a multiple of the divided value. -/
theorem eval_normEq {s : A} (hs : J.eval s = 0) (hq : 2 ≤ q) :
    (f.normEq q u J D).eval s = u ^ q * (f.valueEq q u).eval s := by
  have hpow : (u ^ (q - 1)) ^ 2 = u ^ q * u ^ (q - 2) := by
    rw [← pow_mul, ← pow_add, show (q - 1) * 2 = q + (q - 2) by omega]
  simp only [normEq, valueEq, U, P, H, eval_add, eval_mul, eval_sub, eval_C, eval_one,
    eval_pow, hs, zero_mul, zero_add, add_zero]
  rw [mul_pow u (f.c.eval s), ← sq, mul_pow, hpow]
  ring

/-- The first derivative of the norm equation at a node is a multiple
of the divided derivative. No inverse of q or u occurs. -/
theorem eval_derivative_normEq {s : A} (hs : J.eval s = 0) (hq : 1 ≤ q) :
    (derivative (f.normEq q u J D)).eval s = u ^ (q - 1) * (f.slopeEq q u J D).eval s := by
  have hp : (f.P q u J).eval s = u ^ (q - 1) * f.e.eval s := by simp [P, hs]
  have hu : (f.U q u J D).eval s = u ^ (q - 1) * f.e.eval s := by simp [U, hp, hs]
  have hh : (f.H u J).eval s = u * f.c.eval s := by simp [H, hs]
  have hpow : u ^ q = u ^ (q - 1) * u := by
    rw [← pow_succ, Nat.sub_add_cancel hq]
  unfold normEq slopeEq
  rw [map_sub, map_add, derivative_mul, derivative_C_mul, derivative_pow, map_add]
  simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, hp, hu, hh, hpow, mul_pow]
  ring

end Unknowns

end SectionConjecture.Phase2.OuterNorm
