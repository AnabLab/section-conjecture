import SectionConjecture.LogBound.SeedEstimates.NodeInto
import SectionConjecture.LogBound.SeedEstimates.RenameImage

/-!
# Quantitative data at an intermediate map of the moving system

For (M3), fix both numberings, both gradings, the selected indices and the
vanishing order before moving the centres. On each compact set the analytic
frames are transverse across zero. The full graded minor is estimated only
on the puncture where the splitting is needed.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation

/-- The larger index is always listed first. -/
structure MinorData (I J : Type) where
  m : ℕ
  n : ℕ
  i : Fin m ≃ I
  j : Fin n ≃ J
  d : Fin m → ℤ
  e : Fin n → ℤ
  σ : Fin n → Fin m
  degree : ∀ l, d (σ l) = e l
  b : ℕ

variable {I J P : Type} [Fintype I] [Fintype J] (t : MinorData I J)
    (W : Set P) (G : P → ℂ → ModuleFlag ℂ I) (H : P → ℂ → ModuleFlag ℂ J)

/-- Simultaneous frames for a surjection, with a full column minor. -/
def MinorData.Onto (f : P → Matrix J I ℂ) : Prop :=
  ∃ (r C D c : ℝ) (Φ : P → ℂ → Matrix (Fin t.m) (Fin t.m) ℂ)
      (Ψ : P → ℂ → Matrix (Fin t.n) (Fin t.n) ℂ),
    0 < r ∧ 0 < C ∧ 0 < D ∧ 0 < c ∧
    FrameFamilyBounds W t.d Φ r C ∧ FrameFamilyBounds W t.e Ψ r D ∧
    ∀ p ∈ W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r →
      G p z = push (basisMap ℂ t.i) (push (Φ p z) (std t.d)) ∧
      H p z = push (basisMap ℂ t.j) (push (Ψ p z) (std t.e)) ∧
      c * ‖z‖ ^ t.b ≤
        ‖(((Ψ p z)⁻¹ * (f p).submatrix t.j t.i * Φ p z).submatrix id t.σ).det‖

/-- Simultaneous frames for an injection, with a full row minor. -/
def MinorData.Into (g : P → Matrix I J ℂ) : Prop :=
  ∃ (r C D c : ℝ) (Φ : P → ℂ → Matrix (Fin t.m) (Fin t.m) ℂ)
      (Ψ : P → ℂ → Matrix (Fin t.n) (Fin t.n) ℂ),
    0 < r ∧ 0 < C ∧ 0 < D ∧ 0 < c ∧
    FrameFamilyBounds W t.d Φ r C ∧ FrameFamilyBounds W t.e Ψ r D ∧
    ∀ p ∈ W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r →
      G p z = push (basisMap ℂ t.i) (push (Φ p z) (std t.d)) ∧
      H p z = push (basisMap ℂ t.j) (push (Ψ p z) (std t.e)) ∧
      c * ‖z‖ ^ t.b ≤
        ‖(((Φ p z)⁻¹ * (g p).submatrix t.i t.j * Ψ p z).submatrix t.σ id).det‖

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
