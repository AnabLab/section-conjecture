import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The character of the binary quotient up to sign

[S] 8361–8380 and fxstart 21–31. The monodromy line can carry
a nontrivial quadratic character. Only the square is needed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open Matrix
open scoped Matrix

/-- In the original two-dimensional marking assume the cyclotomic
conjugation of the nilpotent and the determinant of the pairing.
Read the induced character on the top quotient, for the prescribed
nonzero functional killing the nilpotent image. -/
theorem tate_binary_character {K : Type} [Field K]
    (N A : Matrix (Fin 2) (Fin 2) K) (χ : Kˣ)
    (nz : N ≠ 0) (nil : N * N = 0)
    (conj : A * N = (χ : K) • (N * A))
    (det : A.det = (↑(χ⁻¹) : K))
    (q : Fin 2 → K) (nonzero : q ≠ 0) (kill : q ᵥ* N = 0) :
    ∃ ψ : K, q ᵥ* A = ψ • q ∧ ψ ^ 2 = (↑(χ⁻¹) : K) ^ 2 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : K, N = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two N⟩
  obtain ⟨e, f, g, h, rfl⟩ : ∃ e f g h : K, A = !![e, f; g, h] :=
    ⟨_, _, _, _, Matrix.eta_fin_two A⟩
  obtain ⟨p, r, rfl⟩ : ∃ p r : K, q = ![p, r] := ⟨q 0, q 1, by ext i; fin_cases i <;> rfl⟩
  set x : K := ↑χ
  set y : K := ↑(χ⁻¹)
  have hxy : x * y = 1 := Units.mul_inv χ
  have hx : x ≠ 0 := χ.ne_zero
  rw [Matrix.det_fin_two_of] at det
  have hN : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
    rintro ⟨rfl, rfl, rfl, rfl⟩
    exact nz (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have hq : ¬(p = 0 ∧ r = 0) := by
    rintro ⟨rfl, rfl⟩
    exact nonzero (by ext i; fin_cases i <;> rfl)
  have k0 : p * a + r * c = 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun kill 0
  have k1 : p * b + r * d = 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun kill 1
  have n00 : a * a + b * c = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun nil 0) 0
  have n10 : c * a + d * c = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun nil 1) 0
  have n11 : c * b + d * d = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun nil 1) 1
  have c00 : e * a + f * c = x * (a * e + b * g) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun conj 0) 0
  have c01 : e * b + f * d = x * (a * f + b * h) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun conj 0) 1
  have c10 : g * a + h * c = x * (c * e + d * g) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun conj 1) 0
  have c11 : g * b + h * d = x * (c * f + d * h) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun conj 1) 1
  by_cases hp : p = 0
  · subst hp
    have hr : r ≠ 0 := fun hr => hq ⟨rfl, hr⟩
    have hc : c = 0 := (mul_eq_zero.mp (by grind : r * c = 0)).resolve_left hr
    have hd : d = 0 := (mul_eq_zero.mp (by grind : r * d = 0)).resolve_left hr
    subst hc hd
    have ha : a = 0 := (pow_eq_zero_iff two_ne_zero).mp (by grind)
    subst ha
    have hb : b ≠ 0 := fun hb => hN ⟨rfl, hb, rfl, rfl⟩
    have hg : g = 0 :=
      (mul_eq_zero.mp (by grind : x * b * g = 0)).resolve_left (mul_ne_zero hx hb)
    subst hg
    have he : e - x * h = 0 :=
      (mul_eq_zero.mp (by grind : b * (e - x * h) = 0)).resolve_left hb
    refine ⟨h, ?_, by grind⟩
    ext i
    fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm]
  · have hc : c ≠ 0 := by
      intro hc
      subst hc
      have ha : a = 0 := (mul_eq_zero.mp (by grind : p * a = 0)).resolve_left hp
      have hd : d = 0 := (pow_eq_zero_iff two_ne_zero).mp (by grind)
      subst ha hd
      have hb : b = 0 := (mul_eq_zero.mp (by grind : p * b = 0)).resolve_left hp
      exact hN ⟨rfl, hb, rfl, rfl⟩
    have had : d + a = 0 := by
      have := (mul_eq_zero.mp (by grind : c * (a + d) = 0)).resolve_left hc
      grind
    have E10 : p * h - r * g = x * (p * e + r * g) := by
      apply mul_left_cancel₀ hc
      grind
    have E00 : p * (p * f - r * e) = -(x * r * (p * e + r * g)) := by
      apply mul_left_cancel₀ hc
      grind
    have E11 : r * (p * h - r * g) = x * p * (p * f + r * h) := by
      apply mul_left_cancel₀ hc
      grind
    have G1 : p * (p * f + r * h) = r * (p * e + r * g) := by
      apply mul_left_cancel₀ hx
      grind
    have key : x * (p * e + r * g) ^ 2 = p ^ 2 * y := by grind
    refine ⟨(p * e + r * g) / p, ?_, ?_⟩
    · ext i
      fin_cases i
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        grind
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        grind
    · grind

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
