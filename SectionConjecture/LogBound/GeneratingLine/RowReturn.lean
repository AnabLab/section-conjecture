import SectionConjecture.LogBound.GeneratingLine.SharedLanding
import SectionConjecture.LogBound.JointPlan.Centres.PairedRootReturns

/-!
# Return at the measured expansion point

Trchoice 407–416 and trmark 370–395. Fix the opening at each issued
algebraic row. A single extension of the measured embedding works for
every later choice of row, local chart and displacement. In particular
the initial point of the passive segment need not be the chart centre.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open SAV AV Vertical OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Availability
open Metric TorusCharts MarkedCharts

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {g N : ℕ} {V : Universal G g} {U : ScalarOpen V.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {B : Centre U N K L} {σ : k →+* ℂ} {H : Hall} {i : H.A →+* B.ring}
    {y₀ : B.Fibre → H.Mark} {a : H.A}
    {κ : Type} [Field κ] [CharZero κ] [Algebra.IsAlgebraic ℚ κ]
    {J : Type} (row : J → B.ring →+* κ) (σ₀ : κ →+* ℂ)
    (p : J → H.Mark) (first : ∀ j, H.eval (p j) = σ₀.comp ((row j).comp i))

omit [CharZero k] [IsAlgClosed k] in
include first in
/-- The index of an opening remembers the entire issued lift. Different
indices can have identical restrictions to the spread. The same return
acts on every ordered detector of the selected row. -/
theorem returns_at_rows (τ : κ →+* ℂ) :
    ∃ e : ℂ ≃+* ℂ, e.toRingHom.comp σ₀ = τ ∧
    ∀ (l : SharedLanding B σ H i y₀ a) {T : Type} (j : T → J) (ξ : T → B.Fibre)
      (v : ∀ t, ↥(closedBall (0 : Fin (g + (model G).dim) → ℂ) (l.r (ξ t)))),
      (∀ t, l.b (ξ t) (v t) = τ.comp (row (j t))) →
      ∃ q : T → EmbeddingReturn H, ∀ t,
        (q t).x = p (j t) ∧ (q t).y = l.y (ξ t) (v t) ∧ (q t).φ = e.toRingHom ∧
        ∀ {R : Type} [CommRing R] (u : R →+* κ) (χ : R →+* ℂ), χ = τ.comp u →
          (q t).φ.comp (σ₀.comp u) = χ := by
  obtain ⟨e, ext, all⟩ := JointPlan.Centres.LiftPairing.paired_root_returns σ₀ τ
  refine ⟨e, ext, ?_⟩
  intro l T j ξ v actual
  obtain ⟨q, hq⟩ := all (H := H) (fun t => (row (j t)).comp i)
    (fun t => p (j t)) (fun t => l.y (ξ t) (v t)) (fun t => first (j t)) (by
      intro t
      rw [(l.reads (ξ t) (v t)).1, actual, RingHom.comp_assoc])
  refine ⟨q, fun t => ⟨(hq t).1, (hq t).2.1, (hq t).2.2, ?_⟩⟩
  intro R _ u χ eq
  rw [(hq t).2.2, ← RingHom.comp_assoc, ext, eq]

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
