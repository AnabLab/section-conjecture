import SectionConjecture.LogBound.MarkedTransfer.Shift

/-!
# Transport through every doubling depth

Equations (12.5)–(12.6). Use the size certificates of
Lemma 12.2 to keep the set of constants fixed when the
dyadic cut-off increases.
-/

namespace SectionConjecture.LogBound.MarkedTransfer

noncomputable section

open SAV AV Vertical Division Complexity MvPolynomial

variable {k M σ ρ : Type} [Field k] [Field M] [Algebra k M]
  {G : AbVar k} {O : OriginChart G} {n : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {T : Tower s u}

variable (α : Rate T.forms) {r : ℕ} (ψ : k →+* M)
  (hs : ∀ c ∈ α.constants, ψ c = algebraMap k M c)
  (y : Tuple O ρ n k) (q : O.R →ₐ[k] k) (y' : Tuple O ρ n M) (q' : O.R →ₐ[k] M)
  (h : 2 ^ r • O.toChart.point q = O.toChart.point y.q)
  (h' : 2 ^ r • O.toChart.point q' = O.toChart.point y'.q)
  (ha : T.Allowed r q) (hq : ∀ j, ψ (q (u j)) = q' (u j))

include hs h h' ha hq in
/-- The condition on the coefficients is independent of r.
The fixed law controls the denominators and corrections even
if ψ moves other elements of k. -/
theorem discrepancy (i : Fin n) :
    ψ (y.discrepancy s (2 ^ r) q i) = y'.discrepancy s (2 ^ r) q' i := by
  have hs' := α.iterated r
  have hd : ψ (aeval (q ∘ u) (T.level r).den) = aeval (q' ∘ u) (T.level r).den :=
    evaluation hs'.den ψ hs hq
  have hb := ((T.unit_iff r q).mpr ha).map ψ
  rw [hd] at hb
  have he : ψ (aeval (q ∘ u) ((T.level r).shift i)) = aeval (q' ∘ u) ((T.level r).shift i) :=
    evaluation (hs'.shift i) ψ hs hq
  rw [shift T r y q h ha, shift T r y' q' h' ((T.unit_iff r q').mp hb), map_mul, map_neg,
    hd] at he
  exact neg_injective (hb.mul_right_inj.mp he)

include hs h h' ha hq in
/-- With the projected point and the two sets of undivided
logarithm entries fixed, (12.5) is preserved in every slot. -/
theorem divided (hz : ∀ j, ψ (y.z j) = y'.z j) (hv : ∀ j, ψ (y.v j) = y'.v j) :
    ψ ∘ (y.divide s (2 ^ r) q).entries u = (y'.divide s (2 ^ r) q').entries u := by
  have he := discrepancy α ψ hs y q y' q' h h' ha hq
  funext i
  rcases i with j | j | j
  · exact hq j
  · change ψ (1 + y.z j / ((2 ^ r : ℕ) : k)) = 1 + y'.z j / ((2 ^ r : ℕ) : M)
    rw [map_add, map_one, map_div₀, hz, map_natCast]
  · change ψ (1 + (y.v j + y.discrepancy s (2 ^ r) q j) / ((2 ^ r : ℕ) : k)) =
      1 + (y'.v j + y'.discrepancy s (2 ^ r) q' j) / ((2 ^ r : ℕ) : M)
    rw [map_add, map_one, map_div₀, map_add, hv, he, map_natCast]
end
end SectionConjecture.LogBound.MarkedTransfer
