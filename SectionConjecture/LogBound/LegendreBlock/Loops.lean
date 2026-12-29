import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.TensorMonodromy
import OAI.AlgebraicGeometry.ZilberPink.Transport.PolarizedVariation

/-!
# From independent loops to finite monodromy generators

The two pullbacks of a Legendre coefficient are used on a common
punctured line. To get the span on that line, it suffices to lift
pairs of based loops up to homotopy, keeping the base coordinate
fixed. Extract the finite list after fixing the auxiliary mark.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Transport FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix

variable {H S T : Hall} {n : Type} [DecidableEq n] [Fintype n]

/-- The geometric lifting condition for the two maps to the line.
It is imposed fibre by fibre. -/
def Independent (b : Hom S H) (f₁ f₂ : Pass S T) : Prop :=
  let f := f₂.pt.prodMk f₁.pt
  ∀ x, ∀ p : Path (f x) (f x), ∃ q : Path x x,
    FixedBase b.pt q ∧ (q.map f.continuous).Homotopic p

/-- Use independent paths for the two factors, with the dual in the
source position. -/
theorem vertical {b : Hom S H} {f₁ f₂ : Pass S T}
    (indep : Independent b f₁ f₂) {V : ArithmeticSystem 2 T n} (h : Rich V) :
    FullVerticalSpan b ((V.pull f₂).tensor (V.pull f₁).dual) :=
  verticalSpan_of_response
    (fun x => (h.response f₂ x).tensor (h.dual.response f₁ x)) indep

/-- Vertical loops are among the loops at the chosen mark. -/
theorem rich_of_vertical {b : Hom S H} {V : ArithmeticSystem 2 S n}
    (full : FullVerticalSpan b V) : Rich V := by
  rw [rich_betti_iff V S.zero]
  refine top_unique ((full S.zero).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨p, -, rfl⟩
  exact ⟨.mk p, rfl⟩

/-- Extract the finite loops without moving the base point. -/
theorem finite_loops {V : ArithmeticSystem 2 S n} (h : Rich V) (x : S.Mark) :
    ∃ loops : Finset (Path.Homotopic.Quotient (S.loc x) (S.loc x)),
      Algebra.adjoin ℂ {M | ∃ p ∈ loops,
        (V.betti x x p).val.map (algebraMap ℚ ℂ) = M} = ⊤ := by
  classical
  rw [rich_betti_iff V x] at h
  let f := fun p => (V.betti x x p).val.map (algebraMap ℚ ℂ)
  have fg : (Submodule.span ℂ (Set.range f)).FG := by
    rw [show Submodule.span ℂ (Set.range f) = ⊤ from h]
    exact Module.Finite.fg_top
  obtain ⟨s, hs, span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp fg
  choose p hp using fun M : s => hs M.property
  let loops := Finset.univ.image p
  have le : (s : Set _) ⊆ f '' (loops : Set _) := by
    intro M hM
    exact ⟨p ⟨M, hM⟩, Finset.mem_image_of_mem p (Finset.mem_univ _), hp ⟨M, hM⟩⟩
  refine ⟨loops, top_unique ?_⟩
  have gen := (h.ge.trans span.le).trans
    ((Submodule.span_mono le).trans (Algebra.span_le_adjoin ℂ _))
  intro M _
  exact gen (Submodule.mem_top (x := M))

/-- The finite family in the `VariationBase` has the prescribed
arithmetic centre, including the auxiliary cusp coordinate. -/
theorem generates {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] {B : BoundaryPair E ι}
    {V : ArithmeticSystem 2 B.U n} (h : Rich V) (x : B.U.Mark)
    (c : Option ι → E) (atOne : c none = 1)
    (place : B.open.coord (B.U.loc x) = (algebraMap E ℂ) ∘ c) :
    ∃ G : VariationBase B, G.cp = x ∧ G.center none = 1 ∧ G.Generates V := by
  obtain ⟨loops, ok⟩ := finite_loops h x
  exact ⟨⟨x, c, place, loops⟩, rfl, atOne, ok⟩

end
end SectionConjecture.LogBound.LegendreBlock
