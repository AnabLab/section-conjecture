import SectionConjecture.LogBound.CurveAnchor.CutTransport
import SectionConjecture.LogBound.PlaneAnchor.ChartValues
import SectionConjecture.LogBound.PlaneAnchor.RestoreLevel

/-!
# Finite comparison on the original pair of rays

A single representative on an ambient chart suffices for the input
class at the first mark. Move its two restrictions on the face and
on the punctured chart. The two radial probes can have different lengths.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems IteratedPeriods.Etale
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open CurveAnchor CollapseTower
open scoped unitInterval

variable [Current] [ArtinKit] {S J : Hall} {e : Edge S.A J.A} {x y : S.Pt}
    {Z : SchFT S.A} {V : SchFT J.A} {T : Scheme.{0}} {U : T.EtChart}
    {p : Sp S.A ⟶ T} {q : Sp J.A ⟶ T} {A : Cell (SFT T)}

/-- Exchange the two returns with transport across the original rays.
The two last hypotheses are obtained by applying the radial probe at
each end and returning along the swept loops. There is no choice of
a new representative at the second mark. -/
theorem square_of_cuts
    (a : MarkedRay J e x.toRingHom) (b : MarkedRay J e y.toRingHom)
    (r s : I) (hr : 0 < r) (hs : 0 < s) (path : S.Route x y)
    (hZ : LisseCohomology (Cell.single Z)) (hV : LisseCohomology (Cell.single V))
    (C : ChartSquare U p) (B : ChartSquare U q)
    (d : Cell.Along (Cell.single Z) A p) (f : Cell.Along (Cell.single V) A q)
    (u : (S.port x).Lift C.v) (v : (S.port y).Lift C.v)
    (i : (J.port (J.loc ((cut a r hr).lift 1))).Lift B.v)
    (j : (J.port (J.loc ((cut b s hs).lift 1))).Lift B.v)
    (face : EtPath u.up v.up) (star : EtPath i.up j.up)
    (hface : u.pushPath v face = path)
    (hstar : i.pushPath j star = (cut a r hr).up (cut b s hs) path)
    (l : (Cell.single Z).Leg (S.port x)) (l' : (Cell.single Z).Leg (S.port y))
    (k : (Cell.single V).Leg (J.port (J.loc ((cut a r hr).lift 1))))
    (k' : (Cell.single V).Leg (J.port (J.loc ((cut b s hs).lift 1))))
    (m : (Cell.single V).Leg (J.port (J.loc (a.lift 1))))
    (m' : (Cell.single V).Leg (J.port (J.loc (b.lift 1))))
    (c : C(V.pt (J.seat (J.loc (a.lift 1))), Z.pt (S.seat x)))
    (c' : C(V.pt (J.seat (J.loc (b.lift 1))), Z.pt (S.seat y)))
    (n : ℕ) (z : (A.bch U.hom).Het (ZMod (2 ^ n)) 1)
    (w : l.cell.Het (ZMod (2 ^ n)) 1) (hw : C.value d u l z = w)
    (ha : hV.transportHet (2 ^ n) 1 k m ((cut a r hr).up a (.refl _))
        (B.value f i k z) = level l m c 1 (2 ^ n) (C.value d u l z))
    (hb : hV.transportHet (2 ^ n) 1 k' m' ((cut b s hs).up b (.refl _))
        (B.value f j k' z) = level l' m' c' 1 (2 ^ n) (C.value d v l' z)) :
    hV.transportHet (2 ^ n) 1 m m' (a.up b path) (level l m c 1 (2 ^ n) w) =
      level l' m' c' 1 (2 ^ n) (hZ.transportHet (2 ^ n) 1 l l' path w) := by
  subst w
  have central := C.move d u l hZ v l' face z
  have smooth := B.move f i k hV j k' star z
  rw [hface] at central
  rw [hstar] at smooth
  rw [← ha, transport_cuts a b hV r s hr hs path k k' m m', smooth, hb, central]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
