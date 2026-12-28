import SectionConjecture.LogBound.GeneratingLine.SharedLanding

/-!
# The marked path to the displaced landing

Trmark 194–212 and 426–433. Move all detector readings of the same
lift on one segment of the displacement ball. This starts at the
chosen expansion mark and uses the original homomorphisms throughout.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.SharedLanding

open SAV AV Vertical OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Metric TorusCharts MarkedCharts

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {g N : ℕ} {V : Universal G g} {U : ScalarOpen V.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {B : Centre U N K L} {σ : k →+* ℂ} {H : Hall} {i : H.A →+* B.ring}
    {y₀ : B.Fibre → H.Mark} {a : H.A}
    (l : SharedLanding B σ H i y₀ a) (ξ : B.Fibre)
    (x : ↥(closedBall (0 : Fin (g + (model G).dim) → ℂ) (l.r ξ)))

omit [CharZero k] [IsAlgClosed k] in
/-- The whole segment, with its evaluation on the original ring. -/
theorem passive_path :
    ∃ γ : Path (y₀ ξ) (l.y ξ x), ∀ t,
      H.eval (γ t) = (l.b ξ (Path.segment 0 x.val t)).comp i ∧ γ t ∈ l.W := by
  have zero : (0 : Fin (g + (model G).dim) → ℂ) ∈ closedBall 0 (l.r ξ) :=
    mem_closedBall_self (l.pos ξ).le
  have sub : Set.range (Path.segment 0 x.val) ⊆ closedBall 0 (l.r ξ) := by
    rw [Path.range_segment]
    exact (convex_closedBall _ _).segment_subset zero x.property
  let step : Path (⟨0, zero⟩ : ↥(closedBall (0 : Fin (g + (model G).dim) → ℂ) (l.r ξ))) x :=
    { toFun := fun t => ⟨Path.segment 0 x.val t, sub ⟨t, rfl⟩⟩
      continuous_toFun := (Path.segment 0 x.val).continuous.subtype_mk _
      source' := Subtype.ext (Path.segment _ _).source
      target' := Subtype.ext (Path.segment _ _).target }
  exact ⟨(step.map (l.y ξ).continuous).cast (l.first ξ zero).symm rfl, fun t =>
    l.reads ξ (step t)⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.SharedLanding
