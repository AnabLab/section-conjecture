import SectionConjecture.LogBound.Division.Numerators

/-!
# Polynomial equations after division

For Lemma 12.2, concatenate the affine embedding equations with the
fixed equations after the substitution (12.6). Over the principal
open, these are exactly the equations for the inverse image, tested
on points over arbitrary algebras.
-/

open SAV MvPolynomial

namespace SectionConjecture.LogBound.Division

open AV Vertical Clearing

noncomputable section

namespace Formula

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {G : AbVar k} {O : OriginChart G} {σ ρ τ : Type} {n D : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {F : Formula k σ n}
  {g : τ → MvPolynomial (Slots σ ρ n) k} (H : Forms g)

/-- Substitute all numerators and the common denominator. -/
def pull (F : Formula k σ n) (D : ℕ) (j : τ) : MvPolynomial (Slots σ ρ n) k :=
  aeval (pack (F.bottom ρ) (F.top D)) (H.num j)

/-- Evaluate at any point of the graph. The factor on the right
is the same for all equations in the family. -/
theorem pull_eval (h : Computes s u D F) {x y : Tuple O ρ n A} (he : Maps s D x y)
    (hb : IsUnit (aeval (x.entries u) (F.bottom ρ))) (j : τ) :
    aeval (x.entries u) (F.pull H D j) =
      aeval (x.entries u) (F.bottom ρ) ^ H.power * aeval (y.entries u) (g j) := by
  obtain ⟨z, hz, hq⟩ := realize h x hb
  have hzy := hz.unique he
  subst z
  let b := aeval (x.entries u) (F.bottom ρ)
  have ht : aeval (x.entries u) ∘ pack (F.bottom ρ) (F.top D) =
      pack b (fun i => b * y.entries u i) := by
    funext i
    cases i with
    | none => rfl
    | some i => exact hq i
  rw [pull, comp_aeval_apply]
  exact (congrArg (fun w => aeval w (H.num j)) ht).trans (H.spec j _ _)

variable (B : Presentation k u)

/-- The list before adding monomial multiples. -/
def equations (F : Formula k σ n) (D : ℕ) : Fin B.count ⊕ τ → MvPolynomial (Slots σ ρ n) k :=
  Sum.elim (B.chart ρ n) (F.pull H D)

/-- Forward direction, including at the local tuple and at each
algebraic centre. -/
theorem vanish (h : Computes s u D F) {x y : Tuple O ρ n A} (he : Maps s D x y)
    (hb : IsUnit (aeval (x.entries u) (F.bottom ρ)))
    (hy : ∀ j, aeval (y.entries u) (g j) = 0) (j : Fin B.count ⊕ τ) :
    aeval (x.entries u) (F.equations H B D j) = 0 := by
  cases j with
  | inl i => exact B.chart_vanish x i
  | inr j =>
    change aeval _ (F.pull H D j) = 0
    rw [pull_eval H h he hb, hy, mul_zero]

/-- Conversely the chart equations recover the source, and division
by the unit factor recovers the target equations. -/
theorem solve (h : Computes s u D F) (z : Slots σ ρ n → A)
    (hz : ∀ j, aeval z (F.equations H B D j) = 0)
    (hb : IsUnit (aeval z (F.bottom ρ))) :
    ∃ x y, Maps s D x y ∧ x.entries u = z ∧ ∀ j, aeval (y.entries u) (g j) = 0 := by
  obtain ⟨x, rfl⟩ := B.tuple z (fun i => hz (.inl i))
  obtain ⟨y, he, _⟩ := realize h x hb
  refine ⟨x, y, he, rfl, fun j => ?_⟩
  have hj : aeval (x.entries u) (F.pull H D j) = 0 := hz (.inr j)
  rw [pull_eval H h he hb] at hj
  exact (hb.pow H.power).mul_right_inj.mp (hj.trans (mul_zero _).symm)

end Formula

end
end SectionConjecture.LogBound.Division
