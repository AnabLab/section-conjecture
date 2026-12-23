import SectionConjecture.LogBound.Division.Ranks

/-!
# One list on all the division points of a target

Work over extensions of the target field so the choice of a division
point can increase the field. Test nonvanishing at one place, as in
`Tower.extension`, and compute the ranks at every complex embedding.
-/

open SAV MvPolynomial Module

namespace SectionConjecture.LogBound.Division

open AV Vertical Equations Clearing

noncomputable section

namespace Tower

variable {k L : Type} [Field k] [Field L] [Algebra k L]
  {G : AbVar k} {O : OriginChart G} {σ ρ : Type} {n h : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R}
  (b : Tower s u) {E : Relations.System k (Slots σ ρ n) h} (H : Forms E.poly)

/-- The vanishing and rank clauses of Lemma 12.2 on each allowed
division of a single target tuple. -/
def Valid (y : Tuple O ρ n L) : Prop :=
  ∀ {M : Type} [Field M] [CharZero M] [Algebra k M] (f : L →ₐ[k] M)
    (r : ℕ) (q : O.R →ₐ[k] M), 2 ^ r • O.toChart.point q = O.toChart.point (y.map f).q →
    b.Allowed r q →
    let x := (y.map f).divide s (2 ^ r) q
    (∀ R j, aeval (x.entries u) (b.equations H r R j) = 0) ∧
    ∀ (e : M →+* ℂ) (i R : ℕ), i + 1 ≤ R →
      finrank ℂ (Jet.Ambient.Space ℂ (Slots σ ρ n) (i + 1)) -
        finrank ℂ (Jet.images (i + 1) e (x.entries u) (b.equations H r R)) ≤
          (i + 1) ^ (h - 1)

/-- Uniformity over all lifts, orders and embeddings follows from
the diagonal minor at one target. -/
theorem valid [Fintype σ] [Fintype ρ] {y : Tuple O ρ n L} (hy : E.At (y.entries u)) :
    b.Valid H y := by
  intro M _ _ _ f r q hq hb x
  have hx : Maps s (2 ^ r) x (y.map f) := Tuple.maps_divide s (y.map f) q
    (Nat.cast_ne_zero.mpr (by positivity)) hq
  have he := map_minor hy f
  exact ⟨b.vanish H hx hb he, b.rank H hx hb he⟩

end Tower

end
end SectionConjecture.LogBound.Division
