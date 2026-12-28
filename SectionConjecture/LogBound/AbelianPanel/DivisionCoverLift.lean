import SectionConjecture.LogBound.AbelianPanel.DivisionAlong
import SectionConjecture.LogBound.AbelianPanel.DivisionCover
import SectionConjecture.LogBound.AbelianPanel.DivisionRouteLift

/-!
# The relative cell and lifted path of the division cover

Use the coordinates of the tautological point in the iterated base change.
The upper endpoints are actual solutions in the finite étale fibre functor.
They require neither a marking nor a choice of constants on the cover.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink
open Cell Curves.Paths

namespace SectionConjecture.LogBound.AbelianPanel.DivisionCover

variable {H : Hall} {G : AGp (Sp H.E)}
    {Y : G.pt (Sp.pt (algebraMap H.E H.A))} {N : ℕ} (C : DivisionCover Y N)

/-- The same tautological point indexed by the composite structure map.
The change of index is the equality `Sp.pt_map`. -/
def point : G.pt (Sp.pt ((algebraMap H.A C.B).comp (algebraMap H.E H.A))) :=
  G.map (RingHom.id C.B) (by rw [Scheme.pt.map_id, Sp.pt_map]) C.D

lemma point_divides :
    N • C.point = G.map (algebraMap H.A C.B) (Sp.pt_map _ _) Y := by
  rw [point, ← map_nsmul, C.divides]
  apply AGp.pt.ext
  rw [AGp.val_map, Scheme.pt.map_id, AGp.val_map, AGp.val_map]

/-- The geometric map on the actual finite étale cover. -/
abbrev along : Along (divisionCell (algebraMap H.A C.B) C.point) (relative Y)
    (Sp.map (algebraMap H.A C.B)) :=
  divisionAlong (algebraMap H.A C.B) Y N C.point C.point_divides

/-- The cover is smooth over ℚ by étaleness over the Hall. -/
lemma lisse (h : G.AbVar) :
    IteratedPeriods.Etale.LisseCohomology (divisionCell (algebraMap H.A C.B) C.point) := by
  letI : Algebra ℚ C.B := Algebra.compHom C.B (algebraMap ℚ H.A)
  have : Algebra.FormallyEtale ℚ H.E := .of_isSeparable ..
  have : Algebra.FinitePresentation ℚ H.E :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale ℚ H.E := .mk
  have : Algebra.Smooth ℚ H.A := .comp ℚ H.E H.A
  have : Algebra.Smooth ℚ C.B := .comp ℚ H.A C.B
  exact divisionCell_lisse (algebraMap H.A C.B) C.point h

variable {v : H.Mark} (a : Sol (H.eval v) C.B)

/-- The point identity used in the pullbacks on Betti cohomology. -/
lemma seat_eq :
    (Sp.map (algebraMap H.A C.B)).pt (Sp.pt a.toRingHom) = H.seat (H.loc v) :=
  Tangent.seat _ (show a.toRingHom.comp (algebraMap H.A C.B) = H.eval v from
    RingHom.ext a.commutes')

/-- The same identity after projection to the number field. -/
lemma base_eq :
    (Sp.pt ((algebraMap H.A C.B).comp (algebraMap H.E H.A))).map a.toRingHom = base H := by
  rw [← Sp.pt_map, Scheme.pt.map_map,
    show a.toRingHom.comp (algebraMap H.A C.B) = H.eval v from RingHom.ext a.commutes',
    map_eval]

/-- Evaluating the section defining `along` recovers the division point
represented by the given solution. -/
lemma point_specialize :
    G.map a.toRingHom (C.base_eq a) C.point = C.specialize (map_eval v) a := by
  apply AGp.pt.ext
  unfold point specialize
  rw [AGp.val_map, AGp.val_map, Scheme.pt.map_id, AGp.val_map]

/-- Lift a marked route starting from the specified division point.
The endpoint is the transported solution, and the route equality is
in exactly the form used by `DivisionTorsion.row_betti`. -/
theorem liftRoute {s t : H.Mark} (q : H.Route (H.loc s) (H.loc t))
    (d : G.pt (base H)) (hd : N • d = atMark G Y s) :
    ∃ a : Sol (H.eval s) C.B,
      let b : Sol (H.eval t) C.B :=
        EtalePathAction.sol (x := H.eval s) (y := H.eval t) q a
      C.specialize (map_eval s) a = d ∧
      N • C.specialize (map_eval s) a = atMark G Y s ∧
      N • C.specialize (map_eval t) b = atMark G Y t ∧
      ∃! r : ComplexEtalePath (Sp.pt a.toRingHom) (Sp.pt b.toRingHom),
        mapEtalePath (Sp.map (algebraMap H.A C.B)) (C.seat_eq a) (C.seat_eq b) r = q := by
  have : IsNoetherianRing H.A := Algebra.FiniteType.isNoetherianRing H.E H.A
  obtain ⟨a, ha, -⟩ := C.lift (map_eval s) d hd
  let b : Sol (H.eval t) C.B :=
    EtalePathAction.sol (x := H.eval s) (y := H.eval t) q a
  exact ⟨a, ha, C.specialize_nsmul (map_eval s) a, C.specialize_nsmul (map_eval t) b,
    lift_affine_route_sol (x := H.eval s) (y := H.eval t) a q⟩

end SectionConjecture.LogBound.AbelianPanel.DivisionCover
