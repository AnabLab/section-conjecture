import SectionConjecture.LogBound.RationalJets.Embeddings
import SectionConjecture.LogBound.Complexity.Rows

/-!
# Specializing rational coordinates at a marked division

Lemma 12.2 (`lem:equations`). Recover the equations before the
common scalar clearing, so that after adjoining the new coordinates
one clearing can be used on the combined list.
-/

namespace SectionConjecture.LogBound.RationalJets

noncomputable section

open MvPolynomial Module
open Equations.Jet Equations.Jet.Ambient Division.Evaluation

variable {σ τ κ ρ : Type} {i R : ℕ}

variable {k L : Type} [Field k] [Field L] [Algebra k L]
  {P : Data k σ τ} {x : σ → L} {y : τ → L} {f : κ → MvPolynomial σ k}

open SAV AV Vertical Division Complexity

/-- The two pointwise conditions for applying the rank estimate. -/
structure Valid (h : ℕ) (x : σ → L) (f : κ → MvPolynomial σ k) : Prop where
  vanish : ∀ j, aeval x (f j) = 0
  rank : ∀ (e : L →+* ℂ) (i R : ℕ), i + 1 ≤ R → remaining i R e x f ≤ (i + 1) ^ (h - 1)

/-- The permitted exponent of the jet order stays the same on
the graph at every centre where the fixed formulas are defined. -/
theorem Valid.graph [Finite σ] [Finite τ] {h : ℕ} (v : Valid h x f) (hx : P.Defined x)
    (hy : P.Solves x y) : Valid h (Sum.elim x y) (P.graph f) where
  vanish := hy.extend v.vanish
  rank e i R hi := (P.remaining_eq v.vanish hx hy e hi).trans_le (v.rank e i R hi)

/-- The constant monomial is among the multipliers already for
cutoff one. -/
theorem unmultiplied (hf : ∀ j, aeval x (equations 1 f j) = 0) :
    ∀ j, aeval x (f j) = 0 := by
  intro j
  simpa [equations] using hf (⟨0, by simp⟩, j)

variable [CharZero k] {G : AbVar k} {O : OriginChart G} {n h : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R}
  {b : Tower s u} {E : Equations.Relations.System k (Slots σ ρ n) h}
  {a : Rate b.forms} {H : Clearing.Forms E.poly} {D : IntegralRows a H}

/-- Recover the original equations at the actual divided tuple
in every extension field, before clearing denominators. -/
theorem valid {z : Tuple O ρ n L} (hz : D.Valid z)
    {M : Type} [Field M] [CharZero M] [Algebra k M]
    (φ : L →ₐ[k] M) (r : ℕ) (q : O.R →ₐ[k] M)
    (hq : 2 ^ r • O.toChart.point q = O.toChart.point (z.map φ).q)
    (hb : b.Allowed r q) :
    Valid h (((z.map φ).divide s (2 ^ r) q).entries u)
      ((b.level r).equations H b.chart (2 ^ r)) := by
  obtain ⟨he, hr⟩ := hz φ r q hq hb
  constructor
  · exact unmultiplied (fun j => (D.ground.vanish_iff _).mp (he 1 j))
  · intro e i R hi
    specialize hr e i R hi
    rw [IntegralRows.rows, D.ground.images] at hr
    exact hr

end
end SectionConjecture.LogBound.RationalJets
