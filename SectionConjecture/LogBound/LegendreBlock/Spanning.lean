import SectionConjecture.LogBound.LegendreBlock.Lines
import SectionConjecture.LogBound.LegendreBlock.Rich
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CuspTransvection

/-!
# Generating sections of the Legendre block and its dual

Use the original arithmetic and Betti marks on the common family of
punctured lines. For each direction it suffices to exhibit one section
nonzero at the auxiliary point with the indicated change of marking.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Matrix

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {c : E}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}

/-- Transversality on the original line for the same panel used
in the boundary variation. -/
theorem Model.crossed (m : Model E) : HasTransverseShifts m.X.toArithmeticSystem := by
  have := OAI.NumberTheory.Transcendence.Resolution.assembled
  rw [← m.system]
  exact LegendreFamily.cross m.ok (m.system.symm ▸ m.leg.hasTransvection)

namespace Lines

variable {a : Pair c} (l : Lines P a)

theorem full (x : P.Y) : l.toMarking.Full a.variation.toArithmeticSystem x := by
  let f := a.x₂.pt.prodMk a.x₁.pt
  let V := a.variation.toArithmeticSystem
  have span : MonodromySpan f V (l.mark x) := by
    have h := rich a.model.crossed
    unfold V
    rw [a.system]
    exact (h.response a.x₂ _).tensor (h.dual.response a.x₁ _)
  obtain ⟨R, gen, val⟩ := span
  refine top_unique (gen.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨p, rfl⟩
  have e := congrArg f (l.agrees x)
  obtain ⟨q, vert, hom⟩ := l.loops (P.loc x) (p.cast e.symm e.symm)
  refine ⟨q, vert, (val (l.toMarking.path q) p ?_).symm⟩
  exact hom.pathCast e e

/-- The spanning fields required at an archimedean endpoint, with the
same landing and the same family of lines on the dual side. -/
theorem spans {B D : Bell P (Ix × Ix)} (i : B.Name) (j : D.Name)
    (move : l.toMarking.Moves a.variation.toArithmeticSystem B i)
    (back : l.toMarking.Moves a.variation.toArithmeticSystem.dual D j)
    (nz : ∀ x ∈ P.landing, B.note i x ≠ 0) (nd : ∀ x ∈ P.landing, D.note j x ≠ 0) :
    B.Spans ∧ D.Spans :=
  ⟨fun x hx => l.toMarking.spansAt _ hx (l.full x) i move (nz x hx),
   fun x hx => l.toMarking.spansAt _ hx (l.full x).dual j back (nd x hx)⟩

end Lines
end
end SectionConjecture.LogBound.LegendreBlock
