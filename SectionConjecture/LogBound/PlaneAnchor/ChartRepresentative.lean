import SectionConjecture.LogBound.PlaneAnchor.ChartValues
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-!
# One chart representative before choosing the two short rays

Proper base change is used on the whole family, including the singular
fibre. It supplies an affine chart and a single class on it. The equation
at the first mark survives every compatible auxiliary chart and lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Cell IteratedPeriods.Etale

variable {S V : Scheme.{0}} {p : V ⟶ S} {A : Cell (SFT S)} {D : Cell (SFT V)}
    {x : V.pt ℂ} {N : ℕ}

private theorem chart_value_eq {U : S.EtChart} (C : ChartSquare U p)
    (d : Along D A p) (l : D.Leg (Arch.toGeomPt x))
    {y : Sp ℂ ⟶ U.left} (e : y ≫ U.hom = (Arch.toGeomPt x).hom ≫ p)
    (s : (Arch.toGeomPt x).Lift C.v) (hy : s.hom ≫ C.w = y)
    (z : (A.bch U.hom).Het (ZMod N) 1) :
    C.value d s l z =
      ((A.isCart_bc U.hom).lift (l.arrow.comp d) y e).pullHet (ZMod N) 1 z := by
  rw [ChartSquare.value, ← LinearMap.comp_apply, ← Along.pullHet_comp' _ _ _ _ hy]
  exact congrArg (fun k : Along _ _ _ => k.pullHet (ZMod N) 1 z)
    ((A.isCart_bc U.hom).hom_ext (by simp))

/-- Choose the ambient representative independently of the chart used
for the return. No smoothness of the central fibre is required. -/
theorem chart_representative [NeZero N] {M : SFT S} [IsProper M.π]
    {X : SFT V} (a : SFT.Cart p X M)
    (l : (single X).Leg (Arch.toGeomPt x)) (u : l.cell.Het (ZMod N) 1) :
    ∃ (R : Type) (_ : CommRing R) (g : Sp R ⟶ S) (_ : Etale g)
        (y : Sp ℂ ⟶ Sp R) (_ : y ≫ g = (Arch.toGeomPt x).hom ≫ p)
        (z : ((single M).bch g).Het (ZMod N) 1),
      ∀ (C : ChartSquare (.of g) p) (s : (Arch.toGeomPt x).Lift C.v),
        s.hom ≫ C.w = y → C.value (Along.singleCart a) s l z = u := by
  have := EtCellPBC.assembled.{0}
  obtain ⟨R, i, g, ig, y, e, z, h⟩ := EtCellPBC.spread
    (l.cart.comp (Along.isCart_singleCart a)) (fun _ => show IsProper M.π by infer_instance)
    (R := ZMod N) isOfFinAddOrder_of_finite u
  refine ⟨R, i, g, ig, y, e, z, fun C s hy => ?_⟩
  exact (chart_value_eq C (Along.singleCart a) l e s hy z).trans h

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
