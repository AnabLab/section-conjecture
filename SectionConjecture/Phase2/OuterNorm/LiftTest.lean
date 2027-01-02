import SectionConjecture.Phase2.OuterNorm.Isolation

/-!
# Passing the norm system to the lifting theorem

The lifting theorem asks for a single polynomial which does not vanish at
the special solution and an integrality test for points on this principal
open over any algebraically closed extension of the residue field.
-/

namespace SectionConjecture.Phase2.OuterNorm.Parameters

open Polynomial

variable {A k : Type*} [CommRing A] [Field k] {n d q : ℕ} (φ : A →+* k)
  (s : Parameters A d)

/-- A tuple representing the prescribed special solution satisfies the
equations modulo the kernel and belongs to the principal open. -/
theorem special_values {x : Var n d → A}
    (h : (s.map φ).Initial q n (Unknowns.decode (φ ∘ x))) :
    (∀ i, φ (MvPolynomial.eval x (s.equations q n i)) = 0) ∧
      φ (MvPolynomial.eval x (s.openTest n)) ≠ 0 := by
  constructor
  · intro i
    rw [MvPolynomial.eval₂_comp, eval₂_equations]
    exact h.solution i
  · rw [MvPolynomial.eval₂_comp, eval₂_openTest]
    exact h.good

/-- The geometric integrality test over the residue field for the actual
multivariate equations of the norm system. -/
theorem geometric_test (h : (s.map φ).Sampling)
    (hq : 2 < q) (hn : n = q - 2 + q * d)
    (E : Type*) [Field E] [IsAlgClosed E] [Algebra k E] (x : Var n d → E)
    (hx : ∀ j, MvPolynomial.eval₂ ((algebraMap k E).comp φ) x (s.equations q n j) = 0)
    (ho : MvPolynomial.eval₂ ((algebraMap k E).comp φ) x (s.openTest n) ≠ 0) :
    ∀ i, IsIntegral k (x i) := by
  refine h.integral hq hn x ?_ ?_
  · have he : (s.map φ).map (algebraMap k E) = s.map ((algebraMap k E).comp φ) := by
      simp [map, Polynomial.map_map, Function.comp_def]
    intro j
    rw [he, ← eval₂_equations]
    exact hx j
  · rw [eval₂_openTest] at ho
    dsimp only [map]
    rw [Polynomial.map_map]
    exact ho

/-- The equations over the coefficient ring give vanishing after every
base change, with the original degree bounds on all variables. -/
theorem vanishes_of_equations {x : Var n d → A}
    (hx : ∀ j, MvPolynomial.eval x (s.equations q n j) = 0) :
    (Unknowns.decode (φ ∘ x)).Vanishes q n (φ s.u) (φ s.a) (φ s.b) (s.D.map φ) := by
  refine (((s.map φ).values_zero_iff q n (Unknowns.decode (φ ∘ x))).mp ?_).1
  intro j
  rw [← eval₂_equations, ← MvPolynomial.eval₂_comp, hx, map_zero]

end SectionConjecture.Phase2.OuterNorm.Parameters
