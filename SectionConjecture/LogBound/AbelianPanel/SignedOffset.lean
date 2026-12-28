import SectionConjecture.LogBound.AbelianPanel.CycleOffset
import SectionConjecture.LogBound.AbelianPanel.DivisionAtMark
import SectionConjecture.LogBound.AbelianPanel.DivisionTorsion
import SectionConjecture.LogBound.AbelianPanel.DivisionRow

/-!
# The signed row of the marked finite division fibre

For #2720, relativepaths 23–53. The marked root and the torsion basis
come from the original logarithm and its integral periods. The signed
row is evaluated on the very lifts used by arithmetic transport.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Geo AGp Module

namespace SectionConjecture.LogBound.AbelianPanel

open PeriodFlags DivisionTorsion
open SectionConjecture.LogBound.Marking

variable {H : Hall} {G : AGp (Sp H.E)} {h : ℕ} [ExpTheory]
    (E : G.VecExt) (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A))) (v : H.Mark)
    (L : E.total.Lie (base H)) (hL : E.total.exp (base H) L = atMark E.total Z v)
    [PreconnectedSpace (G.pt (base H))]
    {d : Basis (Fin h) H.E ((single G.alg).HN 1)}
    (F : Framed (E.p.pt _ Z) m.betti d) (lat : F.m.Lattice)
    (hg : G.AbVar) (hb : E.total.Balanced (base H))
    (ℓ : Fin h → Dual H.E E.total.ratLie)
    (hd : ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (ℓ j))
    (hc : ∀ j, pullN 1 (extensionMap E Z) (F.c (.inr j)) = relativeInvariant (ℓ j) Z)
    (hr : ∀ j, (F.P.P v).val (.inl ()) (.inr j) = extendDual (base H) (ℓ j) L)
    {N : ℕ} (z : Fin h → ZMod N)

include hg hb hd hc hr in
/-- The logarithm displaced by a cycle reads the signed finite row. -/
theorem Framed.finite_offset_read (i : Unit ⊕ Fin h) :
    logRead E Z v (offsetLog E m hm L (reps z))
      ((exp_offsetLog E m hm L (reps z)).trans hL) (ZMod N)
      ((relative (E.p.pt _ Z)).castB (H.seat (H.loc v)) 1 ℤ (ZMod N) (integralMark lat v i)) =
        divisionVec z i := by
  let r : Unit ⊕ Fin h → ℤ := divisionVec (reps z)
  have reduce_r : (r i : ZMod N) = divisionVec z i := by
    cases i with
    | inl => exact Int.cast_one
    | inr j =>
      change (↑(-reps z j) : ZMod N) = -z j
      rw [Int.cast_neg]
      exact congrArg Neg.neg (congrFun (reduce_reps z) j)
  refine Eq.trans ?_ reduce_r
  apply logRead_of_int E _ Z v _ (ZMod N) (r i) (integralMark lat v i)
  rw [cast_integralMark]
  cases i with
  | inl u =>
    cases u
    rw [F.first_at, logRead_unit]
    exact Int.cast_one.symm
  | inr j =>
    rw [F.offset_read E m hm L (reps z) Z v hL hg hb ℓ hd hc hr]
    exact (Int.cast_neg _).symm

variable [NeZero N] (D : G.pt (Sp.pt ((H.eval v).comp (algebraMap H.E H.A))))
    (hD : N • D = G.map (H.eval v) (Sp.pt_map _ _) (E.p.pt _ Z))

include hL hb hd hc hr in
set_option maxHeartbeats 400000 in
/-- Identify the entire pullback with a multiple of the pulled-back
marked first column on the fibre of the given label. -/
theorem Framed.finite_offset_column {Y : G.pt (base H)}
    (e : G.exp (base H) (E.p.d (base H) L) = Y)
    (point : ((markOfLog m hm hg.toGood N _ e).point z).val = D.val) :
    let g := divisionAlong (H.eval v) (E.p.pt _ Z) N D hD
    let e' := hol_pt_comp (RingHom.id_comp (H.eval v))
    let b := fun j => (relative (E.p.pt _ Z)).castB (H.seat (H.loc v)) 1 ℤ (ZMod N)
      (integralMark lat v j)
    NormalizedRow (.inl ()) (divisionVec z) (fun i => g.pullB (ZMod N) 1 e' (b i)) := by
  intro g e' b
  let w := offsetLog E m hm L (reps z)
  have hw := (exp_offsetLog E m hm L (reps z)).trans hL
  have hdv : (G.exp (base H) ((N : ℂ)⁻¹ • E.p.d (base H) w)).val = D.val := by
    have hpt := offsetLog_point E m hm L (reps z) hg.toGood N e
    rw [reduce_reps, AGp.pt_exp, map_smul] at hpt
    exact (congrArg Subtype.val hpt).trans point
  have col (j) := division_at_mark v D E Z N w hw hg.toGood (NeZero.ne N) hD hdv
    (ZMod.natCast_self N) (b j)
  have read (j) : logRead E Z v w hw (ZMod N) (b j) = divisionVec z j :=
    F.finite_offset_read E m hm Z v L hL lat hg hb ℓ hd hc hr z j
  dsimp only at col
  let p := TwoMarks.lineRoute (T := fibreGroup G v) (RingHom.id ℂ)
    (divisionMarks (H.eval v) D) _ (division_displacement v D _ hdv)
  refine NormalizedRow.of_boundary rfl _ ?_ (TwoMarks.read _ _ (ZMod N) p)
    (TwoMarks.read_boundary _ _ _ p 1)
  intro i
  refine (col i).trans ?_
  rw [read]
  exact congrArg (divisionVec z i • ·)
    (divisionAlong_boundary (H.eval v) (E.p.pt _ Z) N D hD e' (ZMod N) 1)

end SectionConjecture.LogBound.AbelianPanel
