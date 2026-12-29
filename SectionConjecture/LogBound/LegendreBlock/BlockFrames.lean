import SectionConjecture.LogBound.LegendreBlock.Restriction
import SectionConjecture.LogBound.MarkedCharts.CageTorsors

/-!
# Full frames of the Legendre block on the moving line

For trmark 189–209, use the arithmetic system of the same pair that
defines the archimedean block. Choose a frame torsor once at each
level, before varying the vertex or the marking. A fixed positive
bottom level then works for all higher levels.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LegendreBlock

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open MarkedCharts LevelTorsors

variable {H : Hall} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} (P : Cage H) (a : Pair c) (f : Pass P.W (chart c).U)

/-- The full frames at all levels for the pullback along one specified pass. -/
structure BlockFrames where
  level : ∀ b : ℕ, Torsor P.B (GL (Ix × Ix) (ZMod (2 ^ b)))
  frames : ∀ b, IsFrameTorsor (a.good.integral.pull f).onAnchorZ b (level b)

theorem exists_blockFrames : Nonempty (BlockFrames P a f) := by
  choose F hF using exists_frameTorsor_pull P a.good.integral f
  exact ⟨F, hF⟩

variable {P a f}

/-- A single bottom cover under all the higher levels. -/
theorem BlockFrames.reduces (F : BlockFrames P a f) {b₀ b : ℕ}
    (h₀ : 1 ≤ b₀) (h : b₀ ≤ b) :
    Reduces 2 (F.level b) (F.level b₀) :=
  reduces_of_isFrameTorsor _ h₀ h (F.frames b) (F.frames b₀)

namespace Holes

variable {I : Type} {y : I → H.A} (d : Holes P y) (le : E ≤ H.E)

/-- Use the prescribed lifts of the torus coordinates and the original
line coordinate. The pass can be chosen before the frame levels. -/
theorem block_pass (a : Pair (2 : E)⁻¹) (i : I) :
    ∃ f : Pass P.W (chart (2 : E)⁻¹).U,
      f.toHom = (d.common E).toChart (H := H) le i ∧
      f.ψ ((chart (2 : E)⁻¹).open.X none) = P.w ∧
      f.ψ ((chart (2 : E)⁻¹).open.X (some ())) = algebraMap H.A P.B (y i) ∧
      Nonempty (BlockFrames P a f) := by
  obtain ⟨f, hf⟩ := ((d.common E).toChart (H := H) le i).exists_pass
  refine ⟨f, hf, ?_, ?_, exists_blockFrames _ _ _⟩
  · rw [hf, Common.toChart_w]
  · rw [hf, Common.toChart_y]

end Holes
end SectionConjecture.LogBound.LegendreBlock
