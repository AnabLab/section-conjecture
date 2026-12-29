import SectionConjecture.LogBound.LegendreBlock.Orbit
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.TensorMonodromy

/-!
# Spanning on each marked scalar fibre

Fxstart 19–26 and [S] 8310–8340. The loops on a vertical line cover
all the needed based homotopy classes of the coefficient. Apply this
to the same marking on both sides of the pairing.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.LegendreBlock

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Matrix

/-- A single nonzero section in each direction suffices on every
fibre. The lift of the line need not be simply connected. -/
theorem Marking.tate_spanning {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {H : Hall} {n : Type} [DecidableEq n] [Fintype n] (m : Marking P H)
    (V : ArithmeticSystem 2 H n) (rich : Rich V)
    (loops : ∀ x ∈ P.landing, ∀ p : Path (H.loc (m.mark x)) (H.loc (m.mark x)),
      ∃ q : Path (P.loc x) (P.loc x), Marking.Vertical x q ∧ (m.path q).Homotopic p)
    {B D : Bell P n} (i : B.Name) (j : D.Name)
    (move : m.Moves V B i) (back : m.Moves V.dual D j)
    (nz : ∀ x ∈ P.landing, B.note i x ≠ 0) (nd : ∀ x ∈ P.landing, D.note j x ≠ 0) :
    B.Spans ∧ D.Spans := by
  have full (x : P.Y) (hx : x ∈ P.landing) : m.Full V x := by
    rw [rich_betti_iff V (m.mark x)] at rich
    refine top_unique (rich.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨p, rfl⟩
    induction p with
    | mk p =>
      obtain ⟨q, vert, hom⟩ := loops x hx p
      refine ⟨q, vert, ?_⟩
      exact (congrArg (fun r => (V.betti (m.mark x) (m.mark x) r).val.map (algebraMap ℚ ℂ))
        (Path.Homotopic.Quotient.eq.mpr hom)).symm
  exact ⟨fun x hx => m.spansAt _ hx (full x hx) i move (nz x hx),
    fun x hx => m.spansAt _ hx (full x hx).dual j back (nd x hx)⟩

end SectionConjecture.LogBound.LegendreBlock
