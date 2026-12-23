import SectionConjecture.LogBound.Division.Doubling
import SectionConjecture.LogBound.Division.Presentation

/-!
# Numerators of the whole change of coordinates

The multiplicative factor on the Lie coordinates in (12.6) is D.
Remember that the entries of the ambient tuple are 1+Z. In the
vertical slots add the correction computed in the vector kernel.
-/

open SAV MvPolynomial

namespace SectionConjecture.LogBound.Division

open AV Vertical

noncomputable section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {G : AbVar k} {O : OriginChart G} {σ ρ : Type} {n D : ℕ}
  {V : Family G n} {s : V.Normalized O}

/-- The target is uniquely determined by the input, over any
algebra, without a hypothesis on D. -/
theorem Maps.unique {x y z : Tuple O ρ n A} (h : Maps s D x y) (h' : Maps s D x z) :
    y = z := by
  have hq := Infinitesimal.injective O (h.point.symm.trans h'.point)
  have hz := h.horizontal.symm.trans h'.horizontal
  have hv : y.v = z.v := by
    have he := h.vertical
    rw [hq, ← h'.vertical] at he
    exact sub_left_inj.mp (V.injective _ he)
  cases y
  cases z
  simp only [Tuple.mk.injEq]
  exact ⟨hq, hz, hv⟩

namespace Formula

variable (F : Formula k σ n)

/-- The common denominator in the full ambient coordinate ring. -/
def bottom (ρ : Type) : MvPolynomial (Slots σ ρ n) k := rename Sum.inl F.den

/-- Numerator of each shifted Lie coordinate before adding the
vertical correction. -/
def scaled (D : ℕ) (j : ρ ⊕ Fin n) : MvPolynomial (Slots σ ρ n) k :=
  F.bottom ρ * (1 + (D : MvPolynomial (Slots σ ρ n) k) * (X (.inr j) - 1))

/-- All the numerators in (12.6). -/
def top (D : ℕ) : Slots σ ρ n → MvPolynomial (Slots σ ρ n) k
  | .inl i => rename Sum.inl (F.point i)
  | .inr (.inl j) => F.scaled D (.inl j)
  | .inr (.inr i) => F.scaled D (.inr i) + rename Sum.inl (F.shift i)

theorem bottom_eval (z : Slots σ ρ n → A) :
    aeval z (F.bottom ρ) = aeval (z ∘ Sum.inl) F.den := aeval_rename _ _ _

theorem scaled_eval (D : ℕ) (z : Slots σ ρ n → A) (j : ρ ⊕ Fin n) :
    aeval z (F.scaled D j) = aeval (z ∘ Sum.inl) F.den * (1 + D • (z (.inr j) - 1)) := by
  rw [scaled, map_mul, bottom_eval, map_add, map_one, map_mul, map_natCast, map_sub, aeval_X,
    map_one, nsmul_eq_mul]

variable {F} {u : σ → O.R}

/-- Evaluation of the rational formulas gives a point of the graph
and the numerator identities in every slot. -/
theorem realize (h : Computes s u D F) (x : Tuple O ρ n A)
    (hb : IsUnit (aeval (x.entries u) (F.bottom ρ))) :
    ∃ y, Maps s D x y ∧ ∀ i, aeval (x.entries u) (F.top D i) =
      aeval (x.entries u) (F.bottom ρ) * y.entries u i := by
  rw [bottom_eval] at hb
  obtain ⟨p, w, hp, hw, hq, hv⟩ := h.apply x.q hb
  let y : Tuple O ρ n A := ⟨p, D • x.z, w + D • x.v⟩
  have hy : Maps s D x y := by
    refine ⟨hp, rfl, ?_⟩
    change V.ι A (w + D • x.v - D • x.v) = _
    rw [add_sub_cancel_right]
    exact hw
  refine ⟨y, hy, ?_⟩
  rintro (i | i | i)
  · rw [top, aeval_rename, bottom_eval]
    exact hq i
  · rw [top, scaled_eval, bottom_eval]
    change _ * (1 + D • (1 + x.z i - 1)) = _ * (1 + (D • x.z) i)
    rw [add_sub_cancel_left, Pi.smul_apply]
  · rw [top, map_add, scaled_eval, aeval_rename, bottom_eval]
    change aeval (x.q ∘ u) F.den * (1 + D • (1 + x.v i - 1)) +
      aeval (x.q ∘ u) (F.shift i) = aeval (x.q ∘ u) F.den * (1 + (w + D • x.v) i)
    rw [add_sub_cancel_left, hv, Pi.add_apply, Pi.smul_apply, ← mul_add, add_assoc,
      add_comm (D • x.v i)]

end Formula

end
end SectionConjecture.LogBound.Division
