import SectionConjecture.LogBound.AbelianPanel.DivisionCoverLift
import SectionConjecture.LogBound.AbelianPanel.DivisionSpecialize
import SectionConjecture.LogBound.AbelianPanel.SignedOffset

/-!
# Division rows over arbitrary solutions of the cover

Transport acts on solutions over a complex mark. The solution need
not determine any prescribed embedding of the field of constants of
the cover. Base change to that very solution detects the boundary row.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Geo AGp Module

namespace SectionConjecture.LogBound.AbelianPanel

open PeriodFlags DivisionTorsion

variable {H : Hall} {G : AGp (Sp H.E)} {h N : ℕ}

namespace DivisionCover

variable {Y : G.pt (Sp.pt (algebraMap H.E H.A))} (C : DivisionCover Y N)
    {v : H.Mark} (a : Sol (H.eval v) C.B)

lemma eval_eq : a.toRingHom.comp (algebraMap H.A C.B) = H.eval v :=
  RingHom.ext a.commutes'

abbrev localPoint := divisionSpecializePoint (algebraMap H.A C.B) a.toRingHom
  (C.eval_eq a) C.point

lemma localPoint_val : (C.localPoint a).val = (C.specialize (map_eval v) a).val := by
  simp only [← C.point_specialize a, localPoint, divisionSpecializePoint, AGp.val_map]

lemma localPoint_mul :
    N • C.localPoint a = G.map (H.eval v) (Sp.pt_map _ _) Y :=
  divisionSpecializePoint_mul _ _ (C.eval_eq a) C.point Y N C.point_divides

set_option maxHeartbeats 400000 in
theorem row_of_specialize {ι R : Type} [CommRing R] (o : ι) (z : ι → R)
    (b : ι → (relative Y).HB (H.seat (H.loc v)) R 1)
    (row : NormalizedRow o z (fun i =>
      (divisionAlong (H.eval v) Y N (C.localPoint a) (C.localPoint_mul a)).pullB R 1
        (hol_pt_comp (RingHom.id_comp (H.eval v))) (b i))) :
    NormalizedRow o z (fun i => C.along.pullB R 1 (C.seat_eq a) (b i)) := by
  refine NormalizedRow.of_injective _
    ((divisionSpecialize_isCart _ _ (C.eval_eq a) C.point).bijective_pullB R 1
      (hol_pt_comp (RingHom.id_comp a.toRingHom))).1 ?_ row
  exact fun i => divisionSpecialize_pullB _ _ (C.eval_eq a) C.point Y N C.point_divides R 1 (b i)

end DivisionCover

variable [ExpTheory] (E : G.VecExt) (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A))) (v : H.Mark)
    (L : E.total.Lie (base H)) (hL : E.total.exp (base H) L = atMark E.total Z v)

include hL in
lemma project_log : G.exp (base H) (E.p.d (base H) L) = atMark G (E.p.pt _ Z) v := by
  rw [← AGp.pt_exp, hL]
  exact E.p.naturality (H.eval v) (map_eval v) Z

variable [PreconnectedSpace (G.pt (base H))]
    {d : Basis (Fin h) H.E ((single G.alg).HN 1)}
    (F : Framed (E.p.pt _ Z) m.betti d) (lat : F.m.Lattice)
    (hg : G.AbVar) (hb : E.total.Balanced (base H))
    (ℓ : Fin h → Dual H.E E.total.ratLie)
    (hd : ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (ℓ j))
    (hc : ∀ j, pullN 1 (extensionMap E Z) (F.c (.inr j)) = relativeInvariant (ℓ j) Z)
    (hr : ∀ j, (F.P.P v).val (.inl ()) (.inr j) = extendDual (base H) (ℓ j) L)

include hb hd hc hr in
set_option maxHeartbeats 400000 in
/-- The normalized row for the actual chosen lift of the marked point. -/
theorem Framed.cover_row [NeZero N] (C : DivisionCover (E.p.pt _ Z) N)
    (a : Sol (H.eval v) C.B) (z : Fin h → ZMod N)
    (point : (markOfLog m hm hg.toGood N _ (project_log E Z v L hL)).point z =
      C.specialize (map_eval v) a) :
    NormalizedRow (.inl ()) (divisionVec z) (fun i =>
      C.along.pullB (ZMod N) 1 (C.seat_eq a)
        ((relative (E.p.pt _ Z)).castB (H.seat (H.loc v)) 1 ℤ (ZMod N)
          (integralMark lat v i))) := by
  apply C.row_of_specialize a (.inl ()) (divisionVec z) (fun i =>
    (relative (E.p.pt _ Z)).castB (H.seat (H.loc v)) 1 ℤ (ZMod N) (integralMark lat v i))
  exact F.finite_offset_column E m hm Z v L hL lat hg hb ℓ hd hc hr z
    (C.localPoint a) (C.localPoint_mul a) (project_log E Z v L hL)
    ((congrArg Subtype.val point).trans (C.localPoint_val a).symm)

end SectionConjecture.LogBound.AbelianPanel
