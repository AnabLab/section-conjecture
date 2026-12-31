import Mathlib.Algebra.MvPolynomial.Eval
import SectionConjecture.Phase2.OuterNorm.Specialization

/-!
# A square system for the polynomial norm

For §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*. Use the
high coefficients of the norm difference, its divided values and derivatives
at the two exceptional nodes, and d+2 fixed evaluations on the two factors.
The count is `card_eqn_eq_card_var`. Evaluating the system over another
ring gives exactly the same equations there.
-/

noncomputable section

namespace SectionConjecture.Phase2.OuterNorm

open Polynomial

/-- The parameters of the norm equations and the prescribed sample values.
The second quotient is sampled at d+1 points, the first at one. -/
structure Parameters (A : Type*) [CommRing A] (d : ℕ) where
  u : A
  a : A
  b : A
  D : A[X]
  v : Fin (d + 1) → A
  w : Fin (d + 1) → A
  t : A
  r : A

namespace Parameters

variable {A R : Type*} [CommRing A] [CommRing R] {d : ℕ}
  (s : Parameters A d) (q n : ℕ) (f : Unknowns A)

/-- Change the coefficient ring of the entire system. -/
def map (φ : A →+* R) : Parameters R d :=
  ⟨φ s.u, φ s.a, φ s.b, s.D.map φ, φ ∘ s.v, φ ∘ s.w, φ s.t, φ s.r⟩

/-- The polynomial of the two exceptional nodes. -/
def J : A[X] := (X - C s.a) * (X - C s.b)

private def node (i : Fin 2) : A := if i = 0 then s.a else s.b

/-- Left-hand sides of all equations expressed directly on polynomials. -/
def values : Eqn n d → A :=
  Sum.elim (fun i ↦ (f.normEq q s.u s.J s.D).coeff (i.val + 4))
    (Sum.elim (fun i ↦ (f.valueEq q s.u).eval (s.node i))
      (Sum.elim (fun i ↦ (f.slopeEq q s.u s.J s.D).eval (s.node i))
        (Sum.elim (fun i ↦ (f.P₁ + s.D * f.B).eval (s.v i) - s.w i)
          (fun _ ↦ f.P₁.eval s.t - s.r))))

/-- Equations on the coefficients are equivalent to the three blocks
of norm constraints together with the two sets of prescribed values. -/
theorem values_zero_iff :
    (∀ j, s.values q n f j = 0) ↔
      f.Vanishes q n s.u s.a s.b s.D ∧
      (∀ i, (f.P₁ + s.D * f.B).eval (s.v i) = s.w i) ∧ f.P₁.eval s.t = s.r := by
  constructor
  · intro h
    refine ⟨⟨fun i ↦ h (.inl i), ?_, ?_⟩, fun i ↦ sub_eq_zero.mp
      (h (.inr (.inr (.inr (.inl i))))), sub_eq_zero.mp (h (.inr (.inr (.inr (.inr ())))))⟩
    · rintro x (rfl | rfl)
      · exact h (.inr (.inl 0))
      · exact h (.inr (.inl 1))
    · rintro x (rfl | rfl)
      · exact h (.inr (.inr (.inl 0)))
      · exact h (.inr (.inr (.inl 1)))
  · rintro ⟨h, hv, ht⟩ j
    have hn (i : Fin 2) : s.node i = s.a ∨ s.node i = s.b := by
      unfold node
      split <;> simp
    rcases j with i | i | i | i | i
    · exact h.high i
    · exact h.value _ (hn i)
    · exact h.slope _ (hn i)
    · exact sub_eq_zero.mpr (hv i)
    · exact sub_eq_zero.mpr ht

/-- Each equation commutes with any homomorphism of coefficient rings. -/
theorem map_values (φ : A →+* R) (j : Eqn n d) :
    φ (s.values q n f j) = (s.map φ).values q n (f.map φ) j := by
  have hJ : s.J.map φ = (s.map φ).J := by simp [J, map]
  have hn (i : Fin 2) : φ (s.node i) = (s.map φ).node i := by
    simp [node, map, apply_ite φ]
  rcases j with i | i | i | i | i
  · simp only [values, Sum.elim_inl, ← coeff_map, Unknowns.map_normEq, hJ]
    rfl
  · simp only [values, Sum.elim_inr, Sum.elim_inl, ← eval_map_apply, Unknowns.map_valueEq, hn]
    rfl
  · simp only [values, Sum.elim_inr, Sum.elim_inl, ← eval_map_apply, Unknowns.map_slopeEq, hJ, hn]
    rfl
  · simp only [values, Sum.elim_inr, Sum.elim_inl, _root_.map_sub, ← eval_map_apply,
      Polynomial.map_add, Polynomial.map_mul]
    rfl
  · simp only [values, Sum.elim_inr, _root_.map_sub, ← eval_map_apply]
    rfl

/-- Form the equations once in the polynomial ring on the coefficient variables. -/
def equations : Eqn n d → MvPolynomial (Var n d) A :=
  (s.map MvPolynomial.C).values q n (Unknowns.decode MvPolynomial.X)

private theorem map_map {S : Type*} [CommRing S] (φ : A →+* R) (ψ : R →+* S) :
    (s.map φ).map ψ = s.map (ψ.comp φ) := by
  simp [map, Polynomial.map_map, Function.comp_def]

/-- Evaluation after any base change is the original system on the
five decoded polynomials. -/
theorem eval₂_equations (φ : A →+* R) (x : Var n d → R) (j : Eqn n d) :
    MvPolynomial.eval₂ φ x (s.equations q n j) =
      (s.map φ).values q n (Unknowns.decode x) j := by
  let ψ := MvPolynomial.eval₂Hom φ x
  have hc : ψ.comp MvPolynomial.C = φ := by
    ext a
    simp [ψ]
  have hx : ψ ∘ MvPolynomial.X = x := by
    funext i
    simp [ψ]
  change ψ ((s.map MvPolynomial.C).values q n _ j) = _
  rw [map_values, map_map, hc, Unknowns.map_decode, hx]

end Parameters

end SectionConjecture.Phase2.OuterNorm
