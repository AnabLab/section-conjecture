import SectionConjecture.LogBound.TraceCharts.ChartEvaluation

/-!
# Recognition of the transported complex point

Trperiod 981–1013. Projecting a point along the cartesian square
identifies its ground point before evaluating the ground parameters.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open SAV AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Vertical

variable {F k : Type} [Field F] [Field k] [Algebra F ℂ] [Algebra k ℂ]
  {A : AbVar F} {G : AbVar k} {incl : F →+* k}
  (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)
  (a : SFT.Cart (Sp.map incl) (model G).alg (model A).alg)

/-- The point transported from the ground group is characterized by
the projection of its underlying scheme morphism. -/
theorem projection_iff_pointOver (x : G.Point ℂ) (y : A.Point ℂ) :
    (Additive.toMul x).left ≫ a.hom = (Additive.toMul y).left ↔
      x = pointOver hincl a (points A ℂ y) := by
  let t := (AGp.cartAlong (model A) a).pt (base_over hincl)
  constructor
  · intro h
    apply (points G ℂ).eq_symm_apply.mpr
    apply t.eq_symm_apply.mpr
    exact AGp.pt.ext (Scheme.pt.ext h)
  · intro h
    have e := t.eq_symm_apply.mp ((points G ℂ).eq_symm_apply.mp h)
    exact congrArg Scheme.pt.hom (congrArg AGp.pt.val e)

end SectionConjecture.LogBound.TraceCharts
