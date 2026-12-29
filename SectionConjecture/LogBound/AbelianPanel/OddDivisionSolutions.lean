import SectionConjecture.LogBound.AbelianPanel.OddDivisionComparison

/-!
# Reading a transported solution in the shifted relative frame

These are the signed finite rows on a given solution, or on the unique
solution lifting a specified source label. No lattice on the translated
rational basis is used.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies AGp Cell Module Matrix Geo

namespace SectionConjecture.LogBound.AbelianPanel

open PeriodFlags

variable {H J : Hall} {G : AGp (Sp H.E)} {h n : ℕ}
    (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A))) (hg : G.AbVar)
    (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    (num : Fin h → ℤ) (hn : Odd n)
    {d : Basis (Fin h) H.E ((single G.alg).HN 1)}
    (F : Framed (E.p.pt _ Z) m.betti d) (hF : F.P.toArithmeticSystem.Integral)
    (compare : ShiftedDivisionComparison E Z hg m hm L hL num hn hF)
    (r : Pass J H) (s t : J.Mark) (q : J.Route (J.loc s) (J.loc t)) (l : ℕ)

include compare

set_option maxHeartbeats 400000 in
/-- Every solution and its transported solution give the signed row. -/
theorem ShiftedDivisionComparison.solution_row :
    let C := divisionCover hg.toGood (E.p.pt _ Z) (show 0 < 2 ^ l by positivity)
    let x := r.lift s
    let y := r.lift t
    let p := r.sendLift s t q
    ∀ (a : Sol (H.eval x) C.B) (z w : Fin h → ZMod (2 ^ l)),
      (shiftedDivisionMark E Z hg m hm L hL num hn l x).point z =
        C.specialize (map_eval x) a →
      C.specialize (map_eval y) (EtalePathAction.sol (x := H.eval x) (y := H.eval y) p a) =
        (shiftedDivisionMark E Z hg m hm L hL num hn l y).point w →
      divisionVec z = divisionVec w ᵥ*
        (GeneralLinearGroup.map (PadicInt.toZModPow l) ((hF.pull r).trZ s t q)).val := by
  intro C x y p a z w src dst
  obtain ⟨k, pts, move⟩ := compare r s t q l
  refine division_row_of_points pts ?_ ((move a z src).trans dst)
  intro i
  change PadicInt.toZModPow l ((hF.trZ x y p).val i (.inl ())) = _
  rw [F.fixed_boundary hg hF x y p i]
  simp only [apply_ite (PadicInt.toZModPow l), _root_.map_one, _root_.map_zero]

set_option maxHeartbeats 400000 in
/-- The shifted analogue of Framed.division_rows, over any pass. -/
theorem ShiftedDivisionComparison.rows (z : Fin h → ZMod (2 ^ l)) :
    let C := divisionCover hg.toGood (E.p.pt _ Z) (show 0 < 2 ^ l by positivity)
    let x := r.lift s
    let y := r.lift t
    let p := r.sendLift s t q
    ∃ (a : Sol (H.eval x) C.B) (w : Fin h → ZMod (2 ^ l)),
      (shiftedDivisionMark E Z hg m hm L hL num hn l x).point z =
        C.specialize (map_eval x) a ∧
      C.specialize (map_eval y) (EtalePathAction.sol (x := H.eval x) (y := H.eval y) p a) =
        (shiftedDivisionMark E Z hg m hm L hL num hn l y).point w ∧
      divisionVec z = divisionVec w ᵥ*
        (GeneralLinearGroup.map (PadicInt.toZModPow l) ((hF.pull r).trZ s t q)).val := by
  intro C x y p
  let a := shiftedDivisionMark E Z hg m hm L hL num hn l x
  let b := shiftedDivisionMark E Z hg m hm L hL num hn l y
  obtain ⟨u, hu, -⟩ := C.lift (map_eval x) (a.point z) (a.over_point z)
  let v := EtalePathAction.sol (x := H.eval x) (y := H.eval y) p u
  obtain ⟨w, hw⟩ := b.fibre.surjective
    ⟨C.specialize (map_eval y) v, C.specialize_nsmul (map_eval y) v⟩
  have dst : b.point w = C.specialize (map_eval y) v := congrArg Subtype.val hw
  exact ⟨u, w, hu.symm, dst.symm, ShiftedDivisionComparison.solution_row
    E Z hg m hm L hL num hn F hF compare r s t q l u z w hu.symm dst.symm⟩

end SectionConjecture.LogBound.AbelianPanel
