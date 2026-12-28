import SectionConjecture.LogBound.AbelianPanel.DivisionEndpoint
import SectionConjecture.LogBound.AbelianPanel.FiniteBettiPull
import SectionConjecture.LogBound.AbelianPanel.FixedDivision
import SectionConjecture.LogBound.PeriodFlags.CarriedMark

/-!
# Reading the finite arithmetic matrix on division points

For #2720, relativepaths 23–53. Lift each labelled source point along
the specified étale route, and read its image in the target marking.
The two labels are related by the reduction of the original integral
transport matrix. The lifted route may change the constants of the cover.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Geo AGp Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

open PeriodFlags DivisionTorsion

variable {H : Hall} {G : AGp (Sp H.E)} {h : ℕ} [ExpTheory]
    (E : G.VecExt) (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    [PreconnectedSpace (G.pt (base H))]
    {d : Basis (Fin h) H.E ((single G.alg).HN 1)}
    (F : Framed (E.p.pt _ Z) m.betti d) (lat : F.m.Lattice)
    (hA : F.P.toArithmeticSystem.Integral)
    (hg : G.AbVar) (hb : E.total.Balanced (base H))
    (ℓ : Fin h → Dual H.E E.total.ratLie)
    (hd : ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (ℓ j))
    (hc : ∀ j, pullN 1 (extensionMap E Z) (F.c (.inr j)) = relativeInvariant (ℓ j) Z)
    (hr : ∀ v j, (F.P.P v).val (.inl ()) (.inr j) = extendDual (base H) (ℓ j) (L v))
    (s t : H.Mark) (q : H.Route (H.loc s) (H.loc t))
    (l : ℕ) (C : DivisionCover (E.p.pt _ Z) (2 ^ l))

/-- The path coordinates at this mark, using the period logarithm. -/
abbrev divisionMark (v : H.Mark) : PathCoordinates.Mark h (2 ^ l) (atMark G (E.p.pt _ Z) v) :=
  markOfLog m hm hg.toGood (2 ^ l) _ (project_log E Z v (L v) (hL v))

include lat hb hd hc hr in
set_option maxHeartbeats 400000 in
/-- The full row relation at the actual solution transported by q. -/
theorem Framed.division_rows [ArtinKit] (z : Fin h → ZMod (2 ^ l)) :
    ∃ (a : Sol (H.eval s) C.B) (w : Fin h → ZMod (2 ^ l)),
      (divisionMark E m hm Z L hL hg l s).point z = C.specialize (map_eval s) a ∧
      C.specialize (map_eval t) (EtalePathAction.sol (x := H.eval s) (y := H.eval t) q a) =
        (divisionMark E m hm Z L hL hg l t).point w ∧
      divisionVec z = divisionVec w ᵥ* (hA.trZ s t q).val.map (PadicInt.toZModPow l) := by
  let ms := divisionMark E m hm Z L hL hg l s
  let mt := divisionMark E m hm Z L hL hg l t
  obtain ⟨a, ha, -, ht, r, hrq, -⟩ := C.liftRoute q (ms.point z) (ms.over_point z)
  let b := EtalePathAction.sol (x := H.eval s) (y := H.eval t) q a
  obtain ⟨w, hw⟩ := mt.fibre.surjective ⟨C.specialize (map_eval t) b, ht⟩
  have ew : mt.point w = C.specialize (map_eval t) b := congrArg Subtype.val hw
  refine ⟨a, w, ha.symm, ew.symm, ?_⟩
  have source := F.cover_row E m hm Z s (L s) (hL s) lat hg hb ℓ hd hc (hr s) C a z ha.symm
  have target := F.cover_row E m hm Z t (L t) (hL t) lat hg hb ℓ hd hc (hr t) C b w ew
  obtain ⟨f, hf⟩ := target.reading
  exact row_betti lat F.frame.toDefinesArithmeticTransport hA s t q
    (divisionTargetBasis E m hm Z t (L t) (hL t) hg.toGood) (C.lisse hg) C.along
    (Sp.pt a.toRingHom) (Sp.pt b.toRingHom) (C.seat_eq a) (C.seat_eq b) r hrq
    l (.inl ()) (F.fixed_boundary hg hA s t q) (divisionVec z) (divisionVec w)
    source.column f hf rfl

include lat hb hd hc hr in
/-- Apply the row comparison when the source marking is carried to a
name in the target fibre. The hypothesis concerns only the transport
of geometric points, with no assumption on the cohomology matrix. -/
theorem Framed.path_points [ArtinKit]
    (k : PathCoordinates.Mark h (2 ^ l) (atMark G (E.p.pt _ Z) t))
    (carried : ∀ (a : Sol (H.eval s) C.B) z,
      (divisionMark E m hm Z L hL hg l s).point z = C.specialize (map_eval s) a →
      k.point z = C.specialize (map_eval t) (EtalePathAction.sol (x := H.eval s) (y := H.eval t) q a)) :
    PathPoints k (divisionMark E m hm Z L hL hg l t)
      ((hA.trZ s t q).val.map (PadicInt.toZModPow l)) := by
  apply PathPoints.of_source_rows
  intro z
  obtain ⟨a, w, ha, hw, eq⟩ :=
    F.division_rows E m hm Z L hL lat hA hg hb ℓ hd hc hr s t q l C z
  exact ⟨w, (carried a z ha).trans hw, eq⟩

include lat hb hd hc hr in
set_option maxHeartbeats 400000 in
/-- There is a marking in the target fibre carrying every source
label along the given route. Its test points realize the reduction of
the original matrix on this same route. -/
theorem Framed.exists_carried [ArtinKit] :
    ∃ k : PathCoordinates.Mark h (2 ^ l) (atMark G (E.p.pt _ Z) t),
      PathPoints k (divisionMark E m hm Z L hL hg l t)
        ((hA.trZ s t q).val.map (PadicInt.toZModPow l)) ∧
      ∀ (a : Sol (H.eval s) C.B) z,
        (divisionMark E m hm Z L hL hg l s).point z = C.specialize (map_eval s) a →
        k.point z = C.specialize (map_eval t)
          (EtalePathAction.sol (x := H.eval s) (y := H.eval t) q a) := by
  have rows := F.division_rows E m hm Z L hL lat hA hg hb ℓ hd hc hr s t q l C
  obtain ⟨k, hk, eq⟩ := exists_carried_mark (divisionMark E m hm Z L hL hg l t)
    ((hA.trZ s t q).val.map (PadicInt.toZModPow l)) (fun z => by
      obtain ⟨_, w, -, -, hw⟩ := rows z
      exact ⟨w, hw⟩)
  refine ⟨k, hk, ?_⟩
  intro a z ha
  obtain ⟨b, w, hb', hw, row⟩ := rows z
  let ms := divisionMark E m hm Z L hL hg l s
  have e : a = b := (C.lift (map_eval s) (ms.point z) (ms.over_point z)).unique ha.symm hb'.symm
  subst b
  exact (eq z w row).trans hw.symm

end SectionConjecture.LogBound.AbelianPanel
