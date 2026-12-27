import SectionConjecture.LogBound.AbelianPanel.DivisionLevel
import SectionConjecture.LogBound.AbelianPanel.StandardDivision
import SectionConjecture.LogBound.PeriodFlags.PathPointsCut

/-!
# One carried division marking on all the bands of a route

The two point tests determine all transported points, over the residue
ring at any precision. This identifies the projections of a single long
marking with the actual action on each shorter étale division cover.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies
open AGp Cell Module Matrix Geo

namespace SectionConjecture.LogBound

open PeriodFlags PathCoordinates

/-- No choice of inverse to a residue matrix is needed. Compare both
coordinate polynomials at the label of the original point. -/
theorem PeriodFlags.PathPoints.unique_points {V : Type} [AddCommGroup V]
    {Y : V} {h N : ℕ} {a b c : PathCoordinates.Mark h N Y}
    {T : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) (ZMod N)}
    (p : PathPoints a c T) (q : PathPoints b c T) (z : Fin h → ZMod N) :
    a.point z = b.point z := by
  let w := c.pull a z
  have eq : b.pull c w = a.pull c w := by
    funext i
    rw [← b.eval_coords c w i, ← a.eval_coords c w i, ← q.coords, ← p.coords]
  have hz : b.pull c w = z := eq.trans (a.injective
    ((a.point_pull c w).trans (c.point_pull a z)))
  exact (c.point_pull a z).symm.trans
    ((b.point_pull c w).symm.trans (congrArg b.point hz))

namespace AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {h : ℕ}
    (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A))) (hg : G.AbVar)
    (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    (A : Standard E Z m.betti L) (hA : A.F.P.toArithmeticSystem.Integral)

set_option maxHeartbeats 400000 in
/-- Every shorter band uses the projection of the chosen long marking.
The equality is on the division fibre of the short cover itself. -/
theorem Standard.DivisionComparison.bands
    (compare : A.DivisionComparison E Z hg m hm L hL hA)
    {J : Hall} (r : Pass J H) (s t : J.Mark) (q : J.Route (J.loc s) (J.loc t)) (b : ℕ) :
    let x := r.lift s
    let y := r.lift t
    let p := r.sendLift s t q
    ∃ k : PathCoordinates.Mark h (2 ^ b) (atMark G (E.p.pt _ Z) y),
      PathPoints k (divisionMark E m hm Z L hL hg b y)
        (GeneralLinearGroup.map (PadicInt.toZModPow b) ((hA.pull r).trZ s t q)).val ∧
      ∀ (l : ℕ) (hl : l ≤ b),
        let e : 2 ^ b = 2 ^ (b - l) * 2 ^ l := by rw [← pow_add, Nat.sub_add_cancel hl]
        let C := divisionCover hg.toGood (E.p.pt _ Z) (show 0 < 2 ^ l by positivity)
        ∀ (a : Sol (H.eval x) C.B) z,
          (divisionMark E m hm Z L hL hg l x).point z = C.specialize (map_eval x) a →
          (PathLifts.cut k e (by positivity) (by positivity)).point z =
            C.specialize (map_eval y)
              (EtalePathAction.sol (x := H.eval x) (y := H.eval y) p a) := by
  intro x y p
  obtain ⟨k, pts, -⟩ := compare r s t q b
  refine ⟨k, pts, ?_⟩
  intro l hl e C a z ha
  obtain ⟨k', eq, move⟩ := compare r s t q l
  have short := pts.cut hl
  dsimp only at short
  rw [cut_divisionMark E m hm Z L hL hg hl] at short
  exact (short.unique_points eq z).trans (move a z ha)

end AbelianPanel
end SectionConjecture.LogBound
