import SectionConjecture.LogBound.RationalRows.Bound

/-!
# Specialization to the fixed doubling tower

Lemma 12.2 (`lem:equations`). Choose the doubling rate first. The
new field is determined by the old one and the prescribed graph
before the model supplies its algebraic relations.
-/

namespace SectionConjecture.LogBound.RationalRows

noncomputable section

open SAV AV Vertical Division Complexity RationalJets

variable {k σ ρ τ : Type} [Field k] [CharZero k] {G : AbVar k} {O : OriginChart G}
  {n h : ℕ} {V : Family G n} {s : V.Normalized O} {u : σ → O.R}
  {b : Tower s u} {E : Equations.Relations.System k (Slots σ ρ n) h}
  {a : Rate b.forms} {H : Clearing.Forms E.poly}

/-- The core equations before multiplying and clearing. -/
def core (b : Tower s u) (H : Clearing.Forms E.poly) (r : ℕ) :=
  (b.level r).equations H b.chart (2 ^ r)

/-- Recover the original complexity certificate with its precise
ground field. -/
def original (D : IntegralRows a H) : Bound lie a.exponent (core b H) where
  weight := lie_le
  constants := D.bounds.constants
  finite := D.bounds.finite
  one := D.bounds.one
  ground := D.ground
  size := D.bounds.size
  pos := D.bounds.pos
  cost := D.bounds.core

variable {P : Data k (Slots σ ρ n) τ}

/-- Bound on the enlarged tower with the same rate. The identity
of fields lets us include all coefficients before making the
later choices in Lemma 17.1. -/
theorem extended [Algebra.IsAlgebraic ℚ k] (A : Extra P) (D : IntegralRows a H) :
    ∃ B : Bound (weight lie) a.exponent (P.graph ∘ core b H),
      B.ground.field = D.ground.field ⊔ A.ground.field :=
  (original D).extend A

/-- Validity for the enlarged list only needs the pointwise
regularity of the extra coordinates on the chosen division. -/
theorem graph [Finite σ] [Finite ρ] [Finite τ] {D : IntegralRows a H}
    {L : Type} [Field L] [Algebra k L] {z : Tuple O ρ n L} (hz : D.Valid z)
    {M : Type} [Field M] [CharZero M] [Algebra k M]
    (φ : L →ₐ[k] M) (r : ℕ) (q : O.R →ₐ[k] M)
    (hq : 2 ^ r • O.toChart.point q = O.toChart.point (z.map φ).q)
    (hb : b.Allowed r q) :
    let x := ((z.map φ).divide s (2 ^ r) q).entries u
    ∀ y : τ → M, P.Defined x → P.Solves x y →
      Valid h (Sum.elim x y) ((P.graph ∘ core b H) r) := by
  intro x y hx hy
  exact (RationalJets.valid hz φ r q hq hb).graph hx hy

end
end SectionConjecture.LogBound.RationalRows
