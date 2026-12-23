import SectionConjecture.LogBound.JetHeight.Cleared
import SectionConjecture.LogBound.JetHeight.Pivot

/-!
# Jet matrix bounds and algebraic pivots after division

Apply the joint height estimate of Lemma 12.2 (`lem:equations`)
to the actual integral equations of `IntegralRows`. The height of
the centre is an input to this estimate. Its separate control in
terms of the base point requires the geometry of the division tower.
-/

open SAV MvPolynomial OAI.NumberTheory.Transcendence.Arith

namespace SectionConjecture.LogBound.Complexity.IntegralRows

open AV Vertical Division JetHeight

noncomputable section

variable {k σ ρ : Type} [Field k] [CharZero k] {G : AbVar k} {O : OriginChart G}
  {n h : ℕ} {V : Family G n} {s : V.Normalized O} {u : σ → O.R}
  {b : Tower s u} {E : Equations.Relations.System k (Slots σ ρ n) h}
  {a : Rate b.forms} {H : Clearing.Forms E.poly} (L : IntegralRows a H)
  [Finite σ] [Finite ρ]

/-- Joint affine height of every entry and minor, with the exponent
chosen from the fixed group law. The constant works over all
algebraic extension fields and for every centre. -/
theorem jet_height (R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {M : Type} [Field M] [CharZero M] [Algebra.IsAlgebraic ℚ M] [Algebra k M]
        (r i : ℕ) (z : Slots σ ρ n → M),
        affineHeight (joint (matrix i (algebraMap k M) z (L.rows r R))) ≤
          C * ((2 : ℝ) ^ r) ^ a.exponent * (1 + affineHeight z) := by
  let τ := Equations.Jet.Labels (Slots σ ρ n) (Fin b.chart.count ⊕ ↥(E.freeᶜ)) R
  have : Finite τ := b.finite E R
  let A := affineHeight (Subtype.val : pool L.ground → k)
  refine ⟨factor (Nat.card τ) A * (R + L.bounds.size : ℕ),
    mul_nonneg (factor_nonneg (Nat.cast_nonneg _) (affineHeight_nonneg _)) (Nat.cast_nonneg _),
    ?_⟩
  intro M _ _ _ _ r i z
  have hp := L.bounds.pos
  have ho : 0 < L.order r R := Nat.mul_pos (by omega) (by positivity)
  have he := cleared_bound L.ground L.bounds.finite (L.bounds.rows r R) ho (algebraMap k M) z i
  simpa only [rows, order, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, A, τ] using he

/-- One minor whose size realizes the rank bound at every embedding
and which is included in the joint height estimate above. -/
theorem jet_pivot {F M : Type} [Field F] [Algebra k F] [Field M] [Algebra k M] [CharZero M]
    [Algebra.IsAlgebraic ℚ M] {y : Tuple O ρ n F} (hy : L.Valid y)
    (f : F →ₐ[k] M) (r : ℕ) (q : O.R →ₐ[k] M)
    (hq : 2 ^ r • O.toChart.point q = O.toChart.point (y.map f).q)
    (hb : b.Allowed r q) (i R : ℕ) (hi : i + 1 ≤ R) :
    let z := ((y.map f).divide s (2 ^ r) q).entries u
    ∃ P : Pivot (matrix (i + 1) (algebraMap k M) z (L.rows r R)),
      Nat.card (Column (Slots σ ρ n) (i + 1)) - P.index.1.val ≤ (i + 1) ^ (h - 1) ∧
      ∀ e : M →+* ℂ, P.index.1.val =
        Module.finrank ℂ (Equations.Jet.images (i + 1) e z (L.rows r R)) := by
  intro z
  have := b.finite E R
  obtain ⟨P, hP⟩ := pivot (i + 1) z (L.rows r R)
  refine ⟨P, ?_, hP⟩
  let e := (IsAlgClosed.lift (R := ℚ) (S := M) (M := ℂ)).toRingHom
  have := JetHeight.finite (σ := Slots σ ρ n) (i + 1)
  let := Fintype.ofFinite (Column (Slots σ ρ n) (i + 1))
  rw [Nat.card_eq_fintype_card, ← JetHeight.dimension (k := ℂ) (σ := Slots σ ρ n) (d := i + 1), hP e]
  exact (hy f r q hq hb).2 e i R hi

end
end SectionConjecture.LogBound.Complexity.IntegralRows
