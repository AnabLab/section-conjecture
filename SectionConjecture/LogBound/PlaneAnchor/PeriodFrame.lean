import SectionConjecture.LogBound.PlaneAnchor.MarkedPeriods
import SectionConjecture.LogBound.PlaneAnchor.PeriodMinors

/-!
# One frame for the plane periods along the whole face

Choose the panel once, independently of the local calculation. For each
smoothing chart compare the finite terms with the terms at a reference
point (the same pointed curve with free coefficients zero). The reference
pairings imply invertibility in the chart. The resulting factorization uses
the actual periods of that panel in the original marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo
open PlaneAnchor

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] (P : MarkedPlane H n)
    {k : n → ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {w : X → ℂ} {s : X → ℂ → H.Mark}
    {F : ∀ i, n → Fin (k i) → X → ℂ → ℝ → ℂ}
    {U B : ∀ i, n → Fin (k i) → X → ℂ}

/-- The three diagonal pairings are needed only on the reference slice.
Agreement is piece by piece, including the finite logarithm on a crossing
with nonzero residue. -/
theorem periods_at_face [Comparison] {Q : Panel 2 H n}
    (real : Realizes (Cell.singleMap P.j) P.m P.a P.readings Q)
    {N : Matrix n n ℚ} (hN : N * N = 0)
    (sub : ∀ᶠ y in 𝓝 x, ∀ τ, Complex.exp (Node.spin * τ) = w y →
      P.Subdivides (s y τ) (fun i j r => F i j r y τ))
    (h : ∀ i j r, Expansion x w (F i j r) (U i j r) (B i j r))
    (turn : ∀ᶠ y in 𝓝 x, ∀ τ, Complex.exp (Node.spin * τ) = w y →
      P.OneTurn N (s y τ) (s y (τ + 1)))
    {Y : Type*} {x₀ : Y} {V : ∀ i, n → Fin (k i) → Y → ℂ}
    (agree : ∀ i j r, U i j r x = V i j r x₀)
    {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] {e e' : n ≃ I ⊕ (J ⊕ K)}
    (blocks : FaceBlocks (assemble V x₀) e e') :
    assemble U x = assemble V x₀ ∧ IsUnit (assemble U x) ∧
    (∀ i j, AnalyticAt ℂ (fun y => assemble U y i j) x) ∧
    ∀ᶠ y in 𝓝 x, IsUnit (assemble U y) ∧ ∀ τ, Complex.exp (Node.spin * τ) = w y →
      (Q.P (s y τ)).val = (1 + τ • N.map (algebraMap ℚ ℂ)) * assemble U y := by
  have he : assemble U x = assemble V x₀ := by
    ext i j
    change (∑ r, U i j r x) = ∑ r, V i j r x₀
    exact Finset.sum_congr rfl (fun r _ => agree i j r)
  have hu : IsUnit (assemble U x) := he.symm ▸ blocks.unit
  obtain ⟨ha, hf⟩ := P.untwist hN sub h hu turn
  refine ⟨he, hu, ha, ?_⟩
  filter_upwards [hf] with y hy
  exact ⟨hy.1, fun τ hτ => (real.periods _).trans (hy.2 τ hτ).1⟩

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
