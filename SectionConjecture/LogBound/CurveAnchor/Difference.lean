import SectionConjecture.LogBound.CurveAnchor.Winding

/-!
# Relative Kummer shifts on the face

The two face maps can have different endpoints. When the second
pullback of the unit is the first times y, the difference of shifts
is exactly the Kummer shift of y with the relative logarithms.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Curves.Paths
open PeriodLemmas.Kummer

variable {D H : Hall}

private lemma map_shift (g : Hom H D) {x y : H.Pt} {u : D.Aˣ} {v : H.Aˣ}
    {a b : ℂ} {s t : (Sp D.A).pt ℂ}
    (i : g.spec.pt (H.seat x) = s) (j : g.spec.pt (H.seat y) = t)
    (h : Units.map g.ψ.toMonoidHom u = v)
    (ha : Complex.exp a = x v) (hb : Complex.exp b = y v) (r : H.Route x y) :
    shift 2 u a b (mapEtalePath g.spec i j r) = shift 2 v a b r := by
  subst s t
  exact shift_send 2 g.ψ h (log_point ha) (log_point hb) r

/-- Naturality in the marked system's convention for the image route. -/
lemma shift_image (g : Hom H D) {x y : H.Pt} {s t : D.Pt}
    (i : g.pt x = s) (j : g.pt y = t) {u : D.Aˣ} {v : H.Aˣ}
    {a b : ℂ} (h : g.ψ u = v)
    (ha : Complex.exp a = x v) (hb : Complex.exp b = y v) (r : H.Route x y) :
    shift 2 u a b (g.send i j r) = shift 2 v a b r :=
  map_shift g (g.seatOfEq i) (g.seatOfEq j) (Units.ext h) ha hb r

/-- The ratio formula in dyadic coefficients. -/
theorem shift_difference (g j : Hom H D) {x y : H.Pt} {s t o w : D.Pt}
    (gx : g.pt x = s) (gy : g.pt y = t) (jx : j.pt x = o) (jy : j.pt y = w)
    (u : D.Aˣ) (v : H.Aˣ) (h : g.ψ u = j.ψ u * v)
    {a b z z' : ℂ} (ha : Complex.exp a = o u) (hb : Complex.exp b = w u)
    (hz : Complex.exp z = x v) (hz' : Complex.exp z' = y v) (r : H.Route x y) :
    (shift 2 u (a + z) (b + z') (g.send gx gy r) : ℚ_[2]) -
      (shift 2 u a b (j.send jx jy r) : ℚ_[2]) = (shift 2 v z z' r : ℚ_[2]) := by
  let k := Units.map j.ψ.toMonoidHom u
  have h1 : Complex.exp a = x k := by rw [ha, ← jx]; rfl
  have h2 : Complex.exp b = y k := by rw [hb, ← jy]; rfl
  have e : g.ψ u = ↑(k * v) := h
  rw [shift_image g gx gy e (by rw [Complex.exp_add, h1, hz, Units.val_mul, map_mul])
      (by rw [Complex.exp_add, h2, hz', Units.val_mul, map_mul]),
    shift_image j jx jy (v := k) rfl h1 h2,
    shift_add 2 (log_point h1) (log_point h2) (log_point hz) (log_point hz'),
    PadicInt.coe_add, add_sub_cancel_left]

end SectionConjecture.LogBound.CurveAnchor
