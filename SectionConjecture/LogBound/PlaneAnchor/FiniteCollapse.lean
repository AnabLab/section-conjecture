import SectionConjecture.LogBound.PlaneAnchor.Joins

/-!
# Transport on the central classes

C2.16 of the curve construction (#2721). The finite squares compare
the same two towers along the chosen legs at every level.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.SectionFrame

open Matrix Module
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Deep

/-- Pass all finite collapse squares to the fixed section-ray comparison.
The two towers use the same legs at a given mark throughout. -/
theorem collapse_law [Tangent.Current] {S J : Hall} {E : Tangent.Edge S.A J.A}
    {n c y : Type} [DecidableEq n] [Fintype n] [DecidableEq c] [Fintype c]
    (F : SectionFrame E n c y) (C₀ : Panel 2 S c) (D : ArithmeticSystem 2 J n)
    (V W : S.Mark → ATower.{1} 2)
    (u : ∀ s, (V s).Hom (W s))
    (v : ∀ (s t : S.Mark), S.Route (S.loc s) (S.loc t) → (V s).Hom (V t))
    (w : ∀ (s t : S.Mark), S.Route (S.loc s) (S.loc t) → (W s).Hom (W t))
    (finite : ∀ s t r b x,
      (w s t r).f b ((u s).f b x) = (u t).f b ((v s t r).f b x))
    (a : ∀ s, c → (V s).Rat) (d : ∀ s, n → (W s).Rat)
    (ind : ∀ s, LinearIndependent ℚ_[2] (d s))
    (hc : ∀ s, Expresses ((F.collapse s).map (algebraMap ℚ ℚ_[2]))
      ((u s).rat ∘ a s) (d s))
    (hv : ∀ s t r, Expresses (C₀.tr s t r).val ((v s t r).rat ∘ a s) (a t))
    (hw : ∀ s t r, Expresses (D.tr _ _ ((F.ray s).up (F.ray t) r)).val
      ((w s t r).rat ∘ d s) (d t)) :
    F.CollapseLaw C₀ D := by
  intro s t r
  have hcomp : (w s t r).comp (u s) = (u t).comp (v s t r) :=
    ATower.Hom.ext (finite s t r)
  refine ((hv s t r).map (u t).rat).square (hw s t r)
    (((hc s).map (w s t r).rat).congr_left fun j => ?_) (hc t) (ind t)
  have h := congrArg (fun f : (V s).Hom (W t) => f.rat (a s j)) hcomp
  simpa only [ATower.Hom.comp_rat, LinearMap.comp_apply, Function.comp_apply] using h

end SectionConjecture.LogBound.PlaneAnchor.SectionFrame
