import SectionConjecture.LogBound.AbelianPanel.DivisionRows
import SectionConjecture.LogBound.AbelianPanel.IntegralStandard

/-!
# Division transport on one standard abelian panel

For #2720, choose the panel before choosing the pass, the path, or the
finite level. The coordinates refer to its adapted Betti and de Rham
frames. The comparison gives both the action on points of the cover and
the two tests for the polynomial action.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies
open AGp Cell Module Matrix Geo

namespace SectionConjecture.LogBound.AbelianPanel

open PeriodFlags

variable {H : Hall} {G : AGp (Sp H.E)} {h : ℕ}
    (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (hg : G.AbVar) (hu : E.Universal) (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)

section Comparison

variable [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    (A : Standard E Z m.betti L) (hA : A.F.P.toArithmeticSystem.Integral)

/-- Read a route in a pulled-back panel on the division fibre of the
original abelian variety. The path on the cover is the one induced by
this route, including the lift of each endpoint. -/
def Standard.DivisionComparison : Prop :=
  ∀ {J : Hall} (r : Pass J H) (s t : J.Mark) (q : J.Route (J.loc s) (J.loc t)) (l : ℕ),
    let C := divisionCover hg.toGood (E.p.pt _ Z) (show 0 < 2 ^ l by positivity)
    let x := r.lift s
    let y := r.lift t
    let p := r.sendLift s t q
    ∃ k : PathCoordinates.Mark h (2 ^ l) (atMark G (E.p.pt _ Z) y),
      PathPoints k (divisionMark E m hm Z L hL hg l y)
        (GeneralLinearGroup.map (PadicInt.toZModPow l) ((hA.pull r).trZ s t q)).val ∧
      ∀ (a : Sol (H.eval x) C.B) z,
        (divisionMark E m hm Z L hL hg l x).point z = C.specialize (map_eval x) a →
        k.point z = C.specialize (map_eval y)
          (EtalePathAction.sol (x := H.eval x) (y := H.eval y) p a)

include hu in
set_option maxHeartbeats 400000 in
/-- The comparison holds simultaneously for all passes and levels. -/
theorem Standard.division_comparison (lat : A.F.m.Lattice)
    (hc : ∀ j, pullN 1 (extensionMap E Z) (A.F.c (.inr j)) = relativeInvariant (A.b.coord j) Z) :
    A.DivisionComparison E Z hg m hm L hL hA := by
  have := ArtinKit.assembled
  have := UVETheory.assembled
  have hr (v : H.Mark) (j : Fin h) :
      (A.F.P.P v).val (.inl ()) (.inr j) = extendDual (base H) (A.b.coord j) (L v) := by
    rw [A.row, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, extend_coord, Basis.coord_apply]
  intro J r s t q l C x y p
  exact A.F.exists_carried E m hm Z L hL lat hA hg (hu.balanced hg.semi _) A.b.coord
    A.match_d hc hr x y p l C

/-- Identify the action on a prescribed marking. The pointwise premise
can be checked on the long root and cycle columns by
`DivisionCover.carried_of_generators`. -/
theorem Standard.DivisionComparison.path_points
    (compare : A.DivisionComparison E Z hg m hm L hL hA)
    {J : Hall} (r : Pass J H) (s t : J.Mark) (q : J.Route (J.loc s) (J.loc t)) (l : ℕ)
    (k : PathCoordinates.Mark h (2 ^ l) (atMark G (E.p.pt _ Z) (r.lift t)))
    (carried :
      let C := divisionCover hg.toGood (E.p.pt _ Z) (show 0 < 2 ^ l by positivity)
      ∀ (a : Sol (H.eval (r.lift s)) C.B) z,
        (divisionMark E m hm Z L hL hg l (r.lift s)).point z =
          C.specialize (map_eval (r.lift s)) a →
        k.point z = C.specialize (map_eval (r.lift t))
          (EtalePathAction.sol (x := H.eval (r.lift s)) (y := H.eval (r.lift t))
            (r.sendLift s t q) a)) :
    PathPoints k (divisionMark E m hm Z L hL hg l (r.lift t))
      (GeneralLinearGroup.map (PadicInt.toZModPow l) ((hA.pull r).trZ s t q)).val := by
  obtain ⟨k', pts, action⟩ := compare r s t q l
  let C := divisionCover hg.toGood (E.p.pt _ Z) (show 0 < 2 ^ l by positivity)
  let src := divisionMark E m hm Z L hL hg l (r.lift s)
  have eq (z) : k.point z = k'.point z := by
    obtain ⟨a, ha, -⟩ := C.lift (map_eval (r.lift s)) (src.point z) (src.over_point z)
    exact (carried a z ha.symm).trans (action a z ha.symm).symm
  exact ⟨(eq _).trans pts.origin, fun i => (eq _).trans (pts.basis i)⟩

end Comparison

include hu in
/-- Integral calibration, the two standard filtrations, and every
transport comparison hold for a single choice of the geometric panel. -/
theorem standard_with_division :
    letI := ExpTheory.assembled
    letI := hg.toGood.connected (base H)
    ∃ (A : Standard E Z m.betti L) (hA : A.F.P.toArithmeticSystem.Integral)
        (i : (Panel.tate 2 H 0).Map A.F.P),
      i.β = inclusion ℚ (Fin h) ∧ i.Mono ∧ A.F.m.Lattice ∧
        A.DivisionComparison E Z hg m hm L hL hA := by
  letI := ExpTheory.assembled
  letI := hg.toGood.connected (base H)
  obtain ⟨A, lat, hA, hc⟩ := integral_standard E Z hg hu m hm L hL
  obtain ⟨i, hi, mono⟩ := A.F.boundary_inclusion hg
    (unit_arithmetic (m := pointMark H) (pointMark_apply H) (compatible_point H))
  exact ⟨A, hA, i, hi, mono, lat, A.division_comparison E Z hg hu m hm L hL hA lat hc⟩

end SectionConjecture.LogBound.AbelianPanel
