import SectionConjecture.LogBound.Complexity.Rate
import SectionConjecture.LogBound.Division.Relift

/-!
# The vertical correction from the fixed duplication law

Equation (12.5) uses a correction in the vector group.
Keep track of its sign and of the constants the receiving
embedding must fix.
-/

namespace SectionConjecture.LogBound.MarkedTransfer

noncomputable section

open SAV AV Vertical Division Complexity MvPolynomial

variable {k L M σ ρ : Type} [Field k] [Field L] [Algebra k L] [Field M] [Algebra k M]
  {G : AbVar k} {O : OriginChart G} {n : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {T : Tower s u}

/-- The homomorphism only needs to fix the constants used to
build the particular duplication formulas. -/
theorem evaluation {S : Set k} {w : σ → ℕ} {f : MvPolynomial σ k} {a b : ℕ}
    (h : Built S w f a b) (ψ : k →+* M) (hs : ∀ c ∈ S, ψ c = algebraMap k M c)
    {x : σ → k} {y : σ → M} (hx : ∀ i, ψ (x i) = y i) :
    ψ (aeval x f) = aeval y f := by
  induction h with
  | const ha => rw [aeval_C, aeval_C, Algebra.algebraMap_self_apply, hs _ ha]
  | var i => rw [aeval_X, aeval_X, hx]
  | add _ _ hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul _ _ hp hq => rw [map_mul, map_mul, map_mul, hp, hq]
  | increase _ _ _ h => exact h

/-- Sign of the vector correction in (12.5). The shift in the
doubling formulas goes from the division point to the original
point, so it represents the negative of the discrepancy. -/
theorem shift (T : Tower s u) (r : ℕ) (y : Tuple O ρ n L) (q : O.R →ₐ[k] L)
    (h : 2 ^ r • O.toChart.point q = O.toChart.point y.q)
    (ha : T.Allowed r q) (i : Fin n) :
    aeval (q ∘ u) ((T.level r).shift i) =
      aeval (q ∘ u) (T.level r).den * -y.discrepancy s (2 ^ r) q i := by
  obtain ⟨p, w, hp, hw, -, hv⟩ := (T.works r).apply q ((T.unit_iff r q).mpr ha)
  have he : p = y.q := Infinitesimal.injective O (hp.symm.trans h)
  subst p
  have hw' : w = -y.discrepancy s (2 ^ r) q := by
    apply V.injective L
    rw [hw, map_neg, y.discrepancy_eq s q h, neg_sub]
  simpa only [hw', Pi.neg_apply] using hv i

end
end SectionConjecture.LogBound.MarkedTransfer
