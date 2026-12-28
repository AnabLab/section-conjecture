import SectionConjecture.LogBound.PlaneAnchor.PlaneSection
import SectionConjecture.LogBound.PlaneAnchor.FaceBaseChange
import SectionConjecture.LogBound.PlaneAnchor.SourceLink
import SectionConjecture.LogBound.PlaneAnchor.VerticalFibre

/-!
# The plane projection of a plane section

Prefix piece III (part of #2920). A `PlaneSection P Y` carries every input of
`projection_of_strips` except the richness of the block `B.X ⊗ (B.R.pull B.g)∨`. The
time-zero factorization, the pullback of the full-face link and the change of source come
from `edge_face_hom`, `face_link` and `source_link`. Richness follows from a span on one
vertical fibre (`FibreSpan.rich`).

`PlaneSection.anchor_inputs` gives the two hypotheses `projection` and `span` of
`SeedBridge.joint_level_anchor`, for the coefficient `block B.X (B.R.pull B.g)`, from that
span alone.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LegendreFamily

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A} {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : PlaneChart S z F} {Y : Panel 2 S.H n}

namespace PlaneSection

/-- **The plane projection** of a plane section, once its block is rich. -/
theorem projection (hz : Charted E z) (B : PlaneSection P Y)
    (rich : Rich (block B.X (B.R.pull B.g)).toArithmeticSystem) :
    AtProjection Y (PlaneChart.induction S z F hz P) (block B.X (B.R.pull B.g)) :=
  projection_of_strips hz P Y B.X B.π B.M B.ht B.h0
    (fun e g a hg h₀ => Transport.edge_face_hom P B.ρ B.hρ B.π B.hπ e g a hg h₀)
    (fun k g h l => face_link B.π k g h l)
    (fun hC l m h u => source_link hC l m h u)
    B.R B.g B.good B.spec.good (B.wt.trans B.spec.weight.symm) rich B.xP B.overlap B.rP
    B.frame B.coord_eq B.strips B.l B.hl B.link

/-- **The inputs of `SeedBridge.joint_level_anchor`** from a span on one vertical fibre:
the projection and the span, for the same coefficient `block B.X (B.R.pull B.g)`. -/
theorem anchor_inputs (hz : Charted E z) (B : PlaneSection P Y) {s : P.star.U.H.Mark}
    (span : FibreSpan P.base (block B.X (B.R.pull B.g)).toArithmeticSystem s) :
    AtProjection Y (PlaneChart.induction S z F hz P) (block B.X (B.R.pull B.g)) ∧
      ∃ s, FibreSpan P.base (block B.X (B.R.pull B.g)).toArithmeticSystem s :=
  ⟨B.projection hz span.rich, s, span⟩

end PlaneSection

end SectionConjecture.LogBound.PlaneAnchor
