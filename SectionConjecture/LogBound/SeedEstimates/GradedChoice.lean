import SectionConjecture.LogBound.SeedEstimates.NodeLead
import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-! Coefficients retained by an order-normalized Cramer ratio at an image node. -/
set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open PowerSeries OAI.NumberTheory.Transcendence Filter Topology
open scoped PowerSeries

variable {R : Type} [CommRing R]

/-- Remove the first a terms and relabel degree a as degree zero. -/
def dropSeries (a : ℕ) (D : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + a) D

/-- Cramer entry after removing the common vanishing order. -/
def regularRatio (a : ℕ) (N D : R⟦X⟧) : R⟦X⟧ :=
  dropSeries a N * Ring.inverse (dropSeries a D)

open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
variable {m n : ℕ}

/-- The graded columns selected over the fraction field, the least-order pivots and
the columns of the limiting projections. All are fixed before analytic evaluation. -/
structure GradedChoice (m n : ℕ) where
  e : Fin n → ℤ
  σ : Fin n → Fin m
  ρ : ∀ p, StepIx e p → Fin n
  a : ℤ → ℕ
  b : ℕ
  v : Fin n → Fin n

namespace GradedChoice
variable (q : GradedChoice m n)

/-- The matrix supplied here is f times the incoming series frame. -/
def minorAt (B : Matrix (Fin n) (Fin m) R⟦X⟧) (p : ℤ) (τ : StepIx q.e p → Fin n) :
    R⟦X⟧ :=
  ((B.submatrix id (fun l : StepIx q.e p => q.σ l.1)).submatrix τ id).det

def numeratorAt (B : Matrix (Fin n) (Fin m) R⟦X⟧) (i j : Fin n) : R⟦X⟧ :=
  ∑ l : StepIx q.e (q.e j), if q.ρ (q.e j) l = q.v j then
    q.minorAt B (q.e j) (Function.update (q.ρ (q.e j)) l i) else 0

/-- Apply the normalized projections to the selected coordinate vectors. -/
def output (B : Matrix (Fin n) (Fin m) R⟦X⟧) : Matrix (Fin n) (Fin n) R⟦X⟧ :=
  Matrix.of fun i j => regularRatio (q.a (q.e j)) (q.numeratorAt B i j)
    (q.minorAt B (q.e j) (q.ρ (q.e j)))

def vector (j : Fin n) : Fin n → ℂ := Pi.single (q.v j) 1

/-- All minors one larger than the generic graded rank vanish as series.
These identities specialize even when the coefficient map has a kernel. -/
def rankTests (d : Fin m → ℤ) (B : Matrix (Fin n) (Fin m) R⟦X⟧) : Prop :=
  ∀ p : ℤ, let k := Fintype.card (StepIx q.e p) + 1
    ∀ (I : Fin k → Fin n) (J : Fin k → StepIx d p),
      (B.submatrix I fun l => (J l).1).det = 0

/-- The common principal open is chosen to make all the specified leading
coefficients and the determinant of the new frame at the origin units. -/
structure Tests (d : Fin m → ℤ) (B : Matrix (Fin n) (Fin m) R⟦X⟧) : Prop where
  degree : ∀ j, d (q.σ j) = q.e j
  rank : q.rankTests d B
  bounded : ∃ A : ℕ, ∀ p, q.a p ≤ A
  low : ∀ p τ, ∀ k < q.a p, coeff k (q.minorAt B p τ) = 0
  lead : ∀ p, IsUnit (coeff (q.a p) (q.minorAt B p (q.ρ p)))
  fullLow : ∀ k < q.b, coeff k (B.submatrix id q.σ).det = 0
  fullLead : IsUnit (coeff q.b (B.submatrix id q.σ).det)
  basis : IsUnit ((q.output B).map PowerSeries.constantCoeff).det

end GradedChoice

variable {α : Type}

/-- One de Rham Taylor matrix for all specializations, in the coordinates
in which the next arrow is algebraic. -/
def HasSeriesFrame (W : Set α) (φ : α → R →+* ℂ)
    (P : Matrix (Fin m) (Fin m) R⟦X⟧) (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ y ∈ W, ∀ i j, taylorSeries 0 (fun s => Φ y s i j) = PowerSeries.map (φ y) (P i j)

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
