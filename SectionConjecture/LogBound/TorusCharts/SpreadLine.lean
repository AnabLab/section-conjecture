import SectionConjecture.LogBound.TorusCharts.CentredSpread
import SectionConjecture.LogBound.MarkedCharts.LineTests

/-!
# The central line and the moving model on the marking spread

Trmark 95–119 and 175–209. Use one spread for all the generic tests.
The central punctures and auxiliary section are exact lifts. The chart
of the spread includes the finite étale cover itself.
-/

set_option autoImplicit false
noncomputable section

open SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts.Centre

open Vertical AV MvPolynomial MarkedCharts PeriodBounds.MarkedSystems

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]

/-- The étale coordinates on the spread, before descending to ℚ. -/
def spreadChart (B : Centre U N K L) :
    MvPolynomial (Fin (n + (model G).dim)) k →+* B.ring :=
  (algebraMap (Localization.Away B.chart.h) B.ring).comp
    (eval₂Hom (algebraMap k (Localization.Away B.chart.h))
      (fun i => (B.chart.y i).val))

theorem spreadChart_etale (B : Centre U N K L) : B.spreadChart.Etale :=
  RingHom.Etale.stableUnderComposition _ _ B.chart_etale
    (RingHom.etale_algebraMap.mpr B.etale)

/-- Recover the central line for any block in the combined generic list. -/
theorem line_of_tests (B : Centre U N K L) {s : Set L}
    (hu : ∀ y ∈ s, y ≠ 0 → ∃ u : B.ringˣ, B.M.e u = y)
    (P : Finset L) (a : L) (ha : a ∉ P) (sub : lineUnits P a ⊆ s) :
    ∃ C : PuncturedLineData B.ring, B.M.e C.aux = a ∧
      B.M.e '' (C.holes : Set B.ring) = P :=
  liftLine_of_units B.M.e B.M.injective P a ha sub hu

/-- Choose the centre once for all blocks of the generic list. -/
theorem choose_with_lines [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {x : V.family.B k} (hx : U.At x) (hN : 0 < N)
    (K : Type) [Field K] [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [IsFractionRing (MvPolynomial (Fin n) U.C.R) K]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (s : Set L) (hs : s.Finite) :
    ∃ B : Centre U N K L, s ⊆ Set.range B.M.e ∧
      (∀ y ∈ s, y ≠ 0 → ∃ u : B.ringˣ, B.M.e u = y) ∧
      ∀ (P : Finset L) (a : L), a ∉ P → lineUnits P a ⊆ s →
        ∃ C : PuncturedLineData B.ring, B.M.e C.aux = a ∧
          B.M.e '' (C.holes : Set B.ring) = P := by
  obtain ⟨B, hB, hu⟩ := choose hx hN K s hs
  exact ⟨B, hB, hu, B.line_of_tests hu⟩

end SectionConjecture.LogBound.TorusCharts.Centre
