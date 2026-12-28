import SectionConjecture.LogBound.PlaneAnchor.AdjointGlue
import SectionConjecture.LogBound.PlaneAnchor.OpenLifts
import SectionConjecture.LogBound.PlaneAnchor.MeasuredCoefficient

/-!
# Regular columns on the complete plane curve

The form on the affine chart is the one integrated in the original
marking. The extension is constructed on the given complete fibre,
using the cartesian square of the given affine chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Geo LogFam LogSch

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n] (P : MarkedPlane H n)

attribute [local instance] smooth
attribute [local implicit_reducible] SFT.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

/-- Read the original affine representative on its chosen cartesian fibre. -/
theorem forms_eq_pullObj (s : H.Mark) (k : n) :
    (P.readings.forms s k).ω =
      (Cell.Along.pullObj (NΓbase (H.eval s)) (P.cart s).hom (P.cart s).over).f 1
        ((toNΓ P.V).f 1 (P.A k • P.w)) := by
  change (Cell.cohSingleIso (NΓ ℂ) (P.loops s).Y).hom.f 1
    (((P.loops s).v.pull (NΓbase (H.eval s))).f 1
      ((Cell.cohSingleIso (NΓ H.A) P.V).inv.f 1 ((toNΓ P.V).f 1 (P.A k • P.w)))) = _
  rw [P.projection s, Cx.square_f_apply (Cell.Along.pull_single (NΓbase (H.eval s))
    (P.cart s).hom (P.cart s).over), Cx.iso_inv_hom_apply]

variable [Smooth P.X.π] [IsProjective P.X.π]

/-- A global relative one-form restricting to a column gives the extension
at every mark. No identification of two choices of affine fibres is needed. -/
theorem extension_of_global (dim : ∀ x, P.X.π.rdim x = 1)
    (s : H.Mark) (k : n) (z : ((NΓ H.A).obj (op P.X)).E 1)
    (res : ((NΓ H.A).map P.j.op).f 1 z = (toNΓ P.V).f 1 (P.A k • P.w)) :
    Nonempty (P.Extension s k) := by
  let Y := P.X.baseChange (Sp.map (H.eval s))
  let c := P.X.cart (Sp.map (H.eval s))
  have : Smooth Y.π := MorphismProperty.of_isPullback c.pb inferInstance
  have : IsProjective Y.π := MorphismProperty.of_isPullback c.pb inferInstance
  let i := (P.cart s).liftMap c P.j
  have sq := (P.cart s).comm_liftMap c P.j
  let u := Cell.Along.pullObj (NΓbase (H.eval s)) c.hom c.over
  refine ⟨{ Y := Y
            v := Cell.Along.singleCart c
            cart := Cell.Along.isCart_singleCart c
            i := i
            square := ?_
            η := u.f 1 z
            restrict := ?_ }⟩
  · change (P.loops s).v.Comm _ _ _
    rw [P.projection s]
    exact Cell.Along.comm_singleCart sq
  · have hz : ((NΓ H.A).obj (op P.X)).Cycle z :=
      (NΓ_subsingleton_high P.X (i := 1 + 1) (fun x => by rw [dim]; decide)).allEq _ _
    have comm := Cell.Along.pullObj_naturality (NΓbase (H.eval s)) i P.j
      (P.cart s).hom c.hom (P.cart s).over c.over sq.eq
    refine (SFT.pullD_formsD (K := ℂ) (i := 1) i (Y.AlgForms.cl (u.f 1 z))).trans ?_
    apply congrArg ((P.loops s).Y.formsD 1)
    refine (Cx.Hom.H_cl ((NΓ ℂ).map i.op) (hz.map u)).trans ?_
    apply congrArg ((P.loops s).Y.AlgForms.cl)
    exact (Cx.square_f_apply comm z).trans
      ((congrArg _ res).trans (P.forms_eq_pullObj s k).symm)

/-- Exact agreement of two chart representatives gives the low adjoint's
extension. This statement uses no dimension formula for cohomology. -/
theorem extension_on_cover (dim : ∀ x, P.X.π.rdim x = 1)
    {U W : SchFT H.A} {j : U ⟶ P.X} {a : W ⟶ P.V} {b : W ⟶ U}
    (e : IsOpenExcision P.j.hom j.hom) (h : IsPullback a.hom b.hom P.j.hom j.hom)
    (k : n) (v : (rd (Sp.adj U.π)).cdga.Piece 1)
    (eq : Column.restrictForm a (P.A k • P.w) = Column.restrictForm b v) (s : H.Mark) :
    Nonempty (P.Extension s k) := by
  have agree : ((NΓ H.A).map a.op).f 1 ((toNΓ P.V).f 1 (P.A k • P.w)) =
      ((NΓ H.A).map b.op).f 1 ((toNΓ U).f 1 v) := by
    rw [map_toNΓ, map_toNΓ]
    exact congrArg ((toNΓ W).f 1) eq
  obtain ⟨z, hz, -⟩ := glue_regular (j := P.j) (k := j) (a := a) (b := b) e h _ _ agree
  exact P.extension_of_global dim s k z hz

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
