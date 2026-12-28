import SectionConjecture.LogBound.PlaneAnchor.DoubleFactor
import SectionConjecture.LogBound.PlaneAnchor.SimpleResultant

/-!
# The branch test from a good direction

At a zero of the resultant the fibre contains precisely one multiple
root. Its horizontal derivative gives a simple zero of the resultant.
The ordered difference estimates use the second resultant of this
very same polynomial.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open Polynomial

private lemma branch_zero (f : ℂ[X]) :
    f.resultant f.derivative f.natDegree (f.natDegree - 1) = 0 →
      ∃ b : ℂ, f.eval b = 0 ∧ f.derivative.eval b = 0 := by
  intro h
  by_contra! hn
  refine resultant_ne_zero f f.derivative ?_ ?_
  · rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro b
    change f.eval b ≠ 0 ∨ f.derivative.eval b ≠ 0
    exact or_iff_not_imp_left.mpr (by simpa using hn b)
  · rwa [natDegree_derivative]

/-- The branch polynomial and its derivative resultant are both nonzero.
This includes the case of a constant branch polynomial. -/
theorem branch_test (P : Polynomial (Polynomial ℂ))
    (hd : 0 < P.natDegree) (full : ∀ x : ℂ, (P.map (evalRingHom x)).natDegree = P.natDegree)
    (crit : ∀ x : ℂ, let f := P.map (evalRingHom x)
      ∀ y : ℂ, f.eval y = 0 → f.derivative.eval y = 0 →
        (P.eval (C y)).derivative.eval x ≠ 0 ∧ f.derivative.derivative.eval y ≠ 0 ∧
          ∀ b : ℂ, f.eval b = 0 → f.derivative.eval b = 0 → b = y) :
    let D := P.resultant P.derivative P.natDegree (P.natDegree - 1)
    D ≠ 0 ∧ D.resultant D.derivative D.natDegree (D.natDegree - 1) ≠ 0 := by
  intro D
  have simple (a : ℂ) (zero : D.eval a = 0) : D.derivative.eval a ≠ 0 := by
    let f := P.map (evalRingHom a)
    have deg : f.natDegree = P.natDegree := full a
    obtain ⟨b, hb, h₁⟩ := branch_zero f (by
      rw [deg]
      dsimp only [f]
      rw [derivative_map, resultant_map_map]
      exact zero)
    obtain ⟨transverse, h₂, uniq⟩ := crit a b hb h₁
    obtain ⟨H, J, hH, hJ, e, ne, cop⟩ := double_factor f b hb h₁ h₂ uniq
    have nH : H ≠ 0 := fun h => ne_zero_of_natDegree_gt (hd.trans_eq deg.symm)
      (by rw [hH, h, mul_zero])
    exact simple_resultant P a b H J hH ((derivative_map _ _).symm.trans hJ)
      (hH ▸ deg) nH e ne cop transverse
  constructor
  · intro eq
    exact simple 0 (by rw [eq]; simp) (by rw [eq]; simp)
  · intro zero
    obtain ⟨a, ha, da⟩ := branch_zero D zero
    exact simple a ha da

end SectionConjecture.LogBound.PlaneAnchor.Comb
