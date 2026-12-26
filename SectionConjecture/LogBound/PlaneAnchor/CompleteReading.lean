import SectionConjecture.LogBound.PlaneAnchor.SmoothLoop
import SectionConjecture.LogBound.PlaneAnchor.MarkedPlane

/-! # Reading a complete-curve class on a joined affine loop -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Betti
open PlaneAnchor

variable {n : Type} [Fintype n] [DecidableEq n] {H : Hall} (P : MarkedPlane H n)
  {s : H.Mark} {Y : SchFT ℂ} (b : SFT.Cart (Sp.map (H.eval s)) Y P.V)
  (h : (Sp.map (H.eval s)).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt (H.eval s))
  {k : ℕ} {v : Fin (k+1) → Y.pt (Sp.pt (RingHom.id ℂ))}
  (q : ∀ i : Fin k, Path (v i.castSucc) (v i.succ)) (hn : 0 < k)
  (closed : v 0 = v (Fin.last k))

/-- The marked affine reading is the sum on the original arcs in the complete fibre. -/
theorem complete_reading (j : n)
    {c : (cochain ℚ (P.X.pt (Sp.pt (H.eval s)))).E 1}
    (hc : (cochain ℚ (P.X.pt (Sp.pt (H.eval s)))).Cycle c)
    (hcl : (cochain ℚ (P.X.pt (Sp.pt (H.eval s)))).cl c =
      Cell.singleB _ ℚ 1 P.X (P.m.b s j)) :
    loopValue (Clock.loop q hn closed) (Cell.singleB _ ℚ 1 Y
      ((Cell.Along.singleCart b).pullB ℚ 1 h
        (Cell.pullB (Sp.pt (H.eval s)) ℚ 1 (Cell.singleMap P.j) (P.m.b s j)))) =
      ∑ i, pathEval ((q i).map ((P.j.an _).comp (b.an h)).continuous) c := by
  let z : (Cell.single P.X).HB (Sp.pt (H.eval s)) ℚ 1 := P.m.b s j
  change _ = Cell.singleB (Sp.pt (H.eval s)) ℚ 1 P.X z at hcl
  change loopValue (Clock.loop q hn closed) (Cell.singleB _ ℚ 1 Y
    ((Cell.Along.singleCart b).pullB ℚ 1 h
      (Cell.pullB (Sp.pt (H.eval s)) ℚ 1 (Cell.singleMap P.j) z))) = _
  rw [Cell.Along.singleB_pullB_cart, Cell.singleB_pullB, ← pullH_comp_apply, ← hcl,
    pullH_apply, Cx.Hom.H_cl _ hc, Clock.loop_value q hn closed (hc.map _)]
  simp only [pathEval_pull]

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
