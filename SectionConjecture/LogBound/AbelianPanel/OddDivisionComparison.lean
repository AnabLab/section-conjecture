import SectionConjecture.LogBound.AbelianPanel.OddDivisionRows
import SectionConjecture.LogBound.AbelianPanel.DivisionBands

/-!
# Signed division transport in the torsion-normalized period frame

Use the original division covers and the same solutions. Translate the
labels at both ends by the dyadic image of the rational reference cycle.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies AGp Cell Module Matrix Geo

namespace SectionConjecture.LogBound.AbelianPanel

open PeriodFlags

variable {H : Hall} {G : AGp (Sp H.E)} {h n : ℕ}
    (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A))) (hg : G.AbVar)
    (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    (num : Fin h → ℤ) (hn : Odd n)
    {P : Panel 2 H (Unit ⊕ Fin h)} (hP : P.toArithmeticSystem.Integral)

/-- The true logarithm still defines the division point. The rational
reference changes only the label chosen as its origin. -/
abbrev shiftedDivisionMark (l : ℕ) (v : H.Mark) :
    PathCoordinates.Mark h (2 ^ l) (atMark G (E.p.pt _ Z) v) :=
  shiftDivision (divisionMark E m hm Z L hL hg l v) (splitMod num hn l)

/-- All levels and passes for one translated panel. -/
def ShiftedDivisionComparison : Prop :=
  ∀ {J : Hall} (r : Pass J H) (s t : J.Mark) (q : J.Route (J.loc s) (J.loc t)) (l : ℕ),
    let C := divisionCover hg.toGood (E.p.pt _ Z) (show 0 < 2 ^ l by positivity)
    let x := r.lift s
    let y := r.lift t
    let p := r.sendLift s t q
    ∃ k : PathCoordinates.Mark h (2 ^ l) (atMark G (E.p.pt _ Z) y),
      PathPoints k (shiftedDivisionMark E Z hg m hm L hL num hn l y)
        (GeneralLinearGroup.map (PadicInt.toZModPow l) ((hP.pull r).trZ s t q)).val ∧
      ∀ (a : Sol (H.eval x) C.B) z,
        (shiftedDivisionMark E Z hg m hm L hL num hn l x).point z =
          C.specialize (map_eval x) a →
        k.point z = C.specialize (map_eval y)
          (EtalePathAction.sol (x := H.eval x) (y := H.eval y) p a)

set_option maxHeartbeats 400000 in
/-- Transfer the already calibrated comparison through the rational
change of frame. The point on the cover and its continuation are unchanged. -/
theorem Standard.DivisionComparison.shifted
    (A : Standard E Z m.betti L) (hA : A.F.P.toArithmeticSystem.Integral)
    (compare : A.DivisionComparison E Z hg m hm L hL hA)
    (c : Fin h → ℚ) (hc : ∀ i, (n : ℚ) * c i = (num i : ℚ))
    (u : P.Map A.F.P) (hu : u.β = bettiTranslation c) :
    ShiftedDivisionComparison E Z hg m hm L hL num hn hP := by
  intro J r s t q l C x y p
  obtain ⟨k, pts, move⟩ := compare r s t q l
  refine ⟨shiftDivision k (splitMod num hn l), ?_, ?_⟩
  · refine shifted_path_points pts ?_ (splitMod num hn l)
      (odd_translation_mod num hn c hc u hu hA hP x y p l)
    intro i
    change PadicInt.toZModPow l ((hA.trZ x y p).val i (.inl ())) = _
    rw [A.F.fixed_boundary hg hA x y p i]
    simp only [apply_ite (PadicInt.toZModPow l), _root_.map_one, _root_.map_zero]
  · intro a z ha
    unfold shiftedDivisionMark at ha
    rw [shiftDivision_point] at ha ⊢
    exact move a _ ha

theorem cut_shiftedDivisionMark {l b : ℕ} (hl : l ≤ b) (v : H.Mark) :
    PathLifts.cut (shiftedDivisionMark E Z hg m hm L hL num hn b v)
      (show 2 ^ b = 2 ^ (b - l) * 2 ^ l by rw [← pow_add, Nat.sub_add_cancel hl])
      (by positivity) (by positivity) =
    shiftedDivisionMark E Z hg m hm L hL num hn l v := by
  have eq := cut_shiftDivision num hn hl (divisionMark E m hm Z L hL hg b v)
  dsimp only at eq
  rw [cut_divisionMark E m hm Z L hL hg hl] at eq
  exact eq

set_option maxHeartbeats 400000 in
/-- Carry the longest marking once. Its actual cuts give the solution
identity on each shorter cover in the translated labels. -/
theorem ShiftedDivisionComparison.bands
    (compare : ShiftedDivisionComparison E Z hg m hm L hL num hn hP)
    {J : Hall} (r : Pass J H) (s t : J.Mark) (q : J.Route (J.loc s) (J.loc t)) (b : ℕ) :
    let x := r.lift s
    let y := r.lift t
    let p := r.sendLift s t q
    ∃ k : PathCoordinates.Mark h (2 ^ b) (atMark G (E.p.pt _ Z) y),
      PathPoints k (shiftedDivisionMark E Z hg m hm L hL num hn b y)
        (GeneralLinearGroup.map (PadicInt.toZModPow b) ((hP.pull r).trZ s t q)).val ∧
      ∀ (l : ℕ) (hl : l ≤ b),
        let e : 2 ^ b = 2 ^ (b - l) * 2 ^ l := by rw [← pow_add, Nat.sub_add_cancel hl]
        let C := divisionCover hg.toGood (E.p.pt _ Z) (show 0 < 2 ^ l by positivity)
        ∀ (a : Sol (H.eval x) C.B) z,
          (shiftedDivisionMark E Z hg m hm L hL num hn l x).point z =
            C.specialize (map_eval x) a →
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
  rw [cut_shiftedDivisionMark E Z hg m hm L hL num hn hl] at short
  exact (short.unique_points eq z).trans (move a z ha)

end SectionConjecture.LogBound.AbelianPanel
