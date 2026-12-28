import SectionConjecture.LogBound.TorusSelection.GatePrefix
import SectionConjecture.LogBound.JointPlan.Centres.CommonDisplayBand

/-!
# One actual register for all the possible desk choices

The moving block is already included in the cleared lattice of the
padded plans. Keep precisely that register and the anchor from the
given cover. No choice of ground embedding occurs in the construction.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV AV Vertical TorusCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}

variable {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L'] {B : Centre U N K L'}
  {J I H : Type} {D : B.Paths J I H} {σ : k →+* ℂ} {ι : Type} {z : ι → l.T.R}

namespace Coverage

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Groups
open JointPlan.Centres

variable {e : Setup l}

open OAI.AlgebraicGeometry.ZilberPink Availability

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- The dimensions may be fixed before the chosen place determines a
member of the finite family. The scalar labelling may come later. -/
theorem RegisterAt.common_on_cover (a : StageAt e)
    (r : D.OnCover l.sectionAtZero (fun y : e.Y => y.val) σ)
    (i : _) (hu : IsUnit ((r.P.values.coord i).val - 1)) (hi : r.P.values.atOrigin i ≠ 1)
    {T : Type*} [Finite T] (n : ℕ) (W : T → FI)
    (size : ∀ t, W t = FI.of (Fin n))
    (μ : ∀ t, (W t).α → ℝ) (degree cap : T → ℕ) :
    ∃ (P₀ : ℕ) (M L₀ : ℝ), (∀ t j, |μ t j| ≤ M) ∧
      ∀ energy extra : ℝ,
        let u : RegisterAt a := ⟨actualValues r, actualPresentation r, FI.of (Fin n),
          displayBand a.R₀ P₀ energy M (max L₀ extra)⟩
        let j := (chartIndex (f := f)).symm i
        IsUnit ((u.V.coord j).val - 1) ∧ u.V.atOrigin j ≠ 1 ∧
        u.band.twist = 200 * (a.R₀ : ℝ) + energy - a.R₀ ∧
        |200 * (a.R₀ : ℝ) + energy| ≤ (u.band.radius : ℝ) ∧
        (OrientationData.margin u.band.radius : ℝ) ≤ u.band.reach ∧ extra ≤ u.band.reach ∧
        ∀ t, W t = u.W ∧ (OrientationData.margin (cap t) : ℝ) ≤ u.band.reach ∧
          FitsReference u.band a.R₀ (degree t) energy (W := W t) (μ t) := by
  obtain ⟨P₀, M, L₀, bound, all⟩ := common_display_band a.R₀ W μ degree cap
  refine ⟨P₀, M, L₀, bound, ?_⟩
  intro energy extra u j
  obtain ⟨twist, shift, large, more, fits⟩ := all energy extra
  have marked : IsUnit ((u.V.coord j).val - 1) ∧ u.V.atOrigin j ≠ 1 := by
    change IsUnit ((r.P.values.coord (chartIndex j)).val - 1) ∧
      r.P.values.atOrigin (chartIndex j) ≠ 1
    rw [show chartIndex j = i from (chartIndex (f := f)).apply_symm_apply i]
    exact ⟨hu, hi⟩
  exact ⟨marked.1, marked.2, twist, shift, large, more, fun t => ⟨size t, fits t⟩⟩

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
