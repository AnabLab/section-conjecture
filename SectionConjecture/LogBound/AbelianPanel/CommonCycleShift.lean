import SectionConjecture.LogBound.AbelianPanel.StandardPathRead
import SectionConjecture.LogBound.AbelianPanel.CommonLogLift
import SectionConjecture.LogBound.PeriodFlags.TranslatedMarking

/-!
# Comparing a fixed local logarithm to a nominated common root

The difference of the logarithms is an integral period. One integral
record corrects the holomorphic generators and reduces to the finite
change of origin at every level. No small winding or choice of a new
global logarithm is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.AbelianPanel

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies AGp Cell Module Matrix
open JointPlan.Centres JointPlan.Centres.PeriodMarking

variable {H : Hall} {G : AGp (Sp H.E)} {h : ℕ} [ExpTheory]
    {E : G.VecExt} (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))}
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (hg : G.AbVar) (t : H.Mark)
    (w : E.total.Lie (base H)) (hw : E.total.exp (base H) w = atMark E.total Z t)

/-- Fixed minus nominated, in the orientation of Mark.shift. -/
def commonCycle : E.total.lattice (base H) :=
  ⟨L t - w, AGp.exp_eq_exp.mp ((hL t).trans hw.symm)⟩

set_option maxHeartbeats 400000 in
theorem commonCycle_point (l : ℕ) :
    (divisionMark E m hm Z L hL hg l t).point
      (Marking.reduce (2 ^ l) (divisionRecord E m hm (commonCycle hL t w hw))) =
        G.exp (base H) (((2 ^ l : ℕ) : ℂ)⁻¹ • E.p.d (base H) w) := by
  rw [PathCoordinates.Mark.point]
  change G.exp (base H) (((2 ^ l : ℕ) : ℂ)⁻¹ • E.p.d (base H) (L t)) -
    (cycleBasis m hm hg.toGood (2 ^ l)).map _ = _
  rw [cycleBasis_reduce, AGp.divide, int_divisionRecord, dZ_val, ← map_sub, ← smul_sub]
  change G.exp (base H) (((2 ^ l : ℕ) : ℂ)⁻¹ •
    (E.p.d (base H) (L t) - E.p.d (base H) (L t - w))) = _
  rw [map_sub, sub_sub_cancel]

theorem commonCycle_shift (l : ℕ)
    (q : PathCoordinates.Mark h (2 ^ l) (atMark G (E.p.pt _ Z) t))
    (hq : q.root = G.exp (base H) (((2 ^ l : ℕ) : ℂ)⁻¹ • E.p.d (base H) w)) :
    (divisionMark E m hm Z L hL hg l t).shift q =
      Marking.reduce (2 ^ l) (divisionRecord E m hm (commonCycle hL t w hw)) := by
  let p := divisionMark E m hm Z L hL hg l t
  apply p.injective
  rw [commonCycle_point, ← hq]
  change p.root - p.basis.map (p.shift q) = q.root
  exact sub_eq_iff_eq_add.mpr (p.shift_eq q).symm

set_option maxHeartbeats 400000 in
/-- The reduced integer is the exact label of the assigned long root
in the original, fixed division marking. -/
theorem commonCycle_point_at (l : ℕ) {k : Type} [Field k] {Y : AGp (Sp k)}
    (V : Y.VecExt) {u : Sp k ⟶ Sp H.E} (b : AGp.Cart u V.total E.total)
    (r : AGp.Cart u Y G) (comm : b.Comm r V.p E.p)
    {s : (Sp k).pt ℂ} (e : u.pt s = base H) (x : V.total.Lie s)
    (eq : w = b.d e ((2 ^ l : ℕ) • x)) :
    (divisionMark E m hm Z L hL hg l t).point
      (Marking.reduce (2 ^ l) (divisionRecord E m hm (commonCycle hL t w hw))) =
        r.pt e (V.p.pt s (V.total.exp s x)) := by
  rw [commonCycle_point, eq, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr (show (2 ^ l : ℕ) ≠ 0 by positivity)),
    AGp.pt_exp, AGp.Cart.pt_exp, comm.d e]

variable [PreconnectedSpace (G.pt (base H))]
    (A : Standard E Z m.betti L)

include hg in
set_option maxHeartbeats 400000 in
theorem commonCycle_period :
    A.Ω.valᵀ *ᵥ (fun i => (divisionRecord E m hm (commonCycle hL t w hw) i : ℂ)) =
      (extendBasis (base H) A.b).equivFun (L t) -
        (extendBasis (base H) A.b).equivFun w := by
  let z := divisionRecord E m hm (commonCycle hL t w hw)
  funext j
  have eq := integral_lift_period E m hm hg A.absolute A.b.coord A.match_d z j
  unfold z at eq
  rw [liftZ_divisionRecord, extend_coord, Basis.coord_apply] at eq
  rw [← map_sub]
  exact eq

open MvPolynomial

include hg in
set_option maxHeartbeats 400000 in
/-- The same change of coordinates on the polynomial variables reads
the fixed logarithm from the nominated marking. -/
theorem commonCycle_generator {e : Even h} (p : PeriodMarking e)
    (J : Matrix (Fin h) (Fin h) ℂ) (back : A.Ω.valᵀ * J = 1)
    (j : Fin h)
    (hp : p.coord (MvPolynomial.X j) = ShortTranslations.affine A.Ω.valᵀ
      (-((extendBasis (base H) A.b).equivFun w)) j) :
    (p.translate (fun i => (divisionRecord E m hm (commonCycle hL t w hw) i : ℂ))).coord
      (MvPolynomial.X j) = ShortTranslations.affine A.Ω.valᵀ
        (-((extendBasis (base H) A.b).equivFun (L t))) j := by
  let D := (extendBasis (base H) A.b).equivFun
  let z := fun i => (divisionRecord E m hm (commonCycle hL t w hw) i : ℂ)
  have hz : J *ᵥ (D (L t) - D w) = z := by
    have h : A.Ω.valᵀ *ᵥ z = D (L t) - D w := commonCycle_period m hm hL hg t w hw A
    rw [← h, mulVec_mulVec, mul_eq_one_comm.mp back, one_mulVec]
  rw [signed_affine] at hp
  rw [translate_coord, signed_affine]
  have hh := translate_signed back (D w) (D (L t) - D w) j _ hp
  rw [hz, Pi.sub_apply, add_comm (D w j), sub_add_cancel] at hh
  exact hh

end SectionConjecture.LogBound.AbelianPanel
