import SectionConjecture.LogBound.PlaneAnchor.RadialSweep
import SectionConjecture.LogBound.PlaneAnchor.RaySquare
import SectionConjecture.LogBound.PlaneAnchor.FirstValue

/-!
# Finite comparison by lifting a route through one chart

Both shortenings take place after choosing a representative of the
first class on a single étale chart. The geometry of the sweeps can be
chosen independently of the level and the chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open AlgebraicGeometry CategoryTheory Filter
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems IteratedPeriods.Etale
open Smoothing CollapseTower CurveAnchor
open scoped unitInterval Topology

variable [Current] [ArtinKit] {S J : Hall} {F : Edge S.A J.A} {x y : S.Pt}
    {M : SchFT F.A} {Z : SchFT S.A} {V : SchFT J.A}
    (a : SFT.Cart (Sp.map F.base) Z M) (b : SFT.Cart (Sp.map F.loc) V M)
    (d : MarkedRay J F x.toRingHom) (e : MarkedRay J F y.toRingHom)

private def endLeg (V : SchFT J.A) (x : J.Pt) : (Cell.single V).Leg (J.port x) :=
  ⟨_, _, (Cell.single V).isCart_bc _⟩

/-- A route on the retained section gives the square at the two original
marks, for the given class on the whole affine chart. -/
theorem section_square (q : Sp F.A ⟶ Sp ℚ) [IsSFT q]
    (hZ : LisseCohomology (Cell.single Z)) (hV : CompatibleCohomology (Cell.single V))
    (l : (Cell.single Z).Leg (S.port x)) (l' : (Cell.single Z).Leg (S.port y))
    (m : (Cell.single V).Leg (J.port (J.loc (d.lift 1))))
    (m' : (Cell.single V).Leg (J.port (J.loc (e.lift 1))))
    (c : C(V.pt (J.seat (J.loc (d.lift 1))), Z.pt (S.seat x)))
    (c' : C(V.pt (J.seat (J.loc (e.lift 1))), Z.pt (S.seat y)))
    (H : ∀ᶠ r in 𝓝[>] (0 : I), ∀ hr : 0 < r, Nonempty (RadialSweep a b (cut d r hr) r d c))
    (H' : ∀ᶠ s in 𝓝[>] (0 : I), ∀ hs : 0 < s, Nonempty (RadialSweep a b (cut e s hs) s e c'))
    {B K : Type} [CommRing B] [CommRing K] {f : F.A →+* B} [Etale (Sp.map f)]
    (C : ChartSection F f K) {τ₀ τ : K →+* ℂ}
    (h₀ : τ₀.comp C.square.face = x.toRingHom) (h₁ : τ.comp C.square.face = y.toRingHom)
    (p : Route τ₀ τ) (rte : Route x.toRingHom y.toRingHom)
    (hp : send C.square.face h₀ h₁ p = rte)
    (n : ℕ) (z : ((Cell.single M).bch (Sp.map f)).Het (ZMod (2 ^ n)) 1)
    (w : l.cell.Het (ZMod (2 ^ n)) 1)
    (hz : C.faceSquare.value (Cell.Along.singleCart a) (C.faceLift τ₀ h₀) l z = w) :
    hV.transportHet (2 ^ n) 1 m m' (d.up e rte) (level l m c 1 (2 ^ n) w) =
      level l' m' c' 1 (2 ^ n) (hZ.transportHet (2 ^ n) 1 l l' rte w) := by
  have := nhdsGT_neBot_of_exists_gt ⟨1, (zero_lt_one : (0 : I) < 1)⟩
  have pos : ∀ᶠ r in 𝓝[>] (0 : I), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hr₁, hr₂⟩ :=
    (pos.and (H.and (C.eventually_lifted τ₀ h₀ d))).exists
  obtain ⟨s, hs, hs₁, hs₂⟩ := (pos.and (H'.and (C.eventually_lifted τ h₁ e))).exists
  obtain ⟨R⟩ := hr₁ hr
  obtain ⟨L⟩ := hr₂ hr
  obtain ⟨R'⟩ := hs₁ hs
  obtain ⟨L'⟩ := hs₂ hs
  obtain ⟨face, star⟩ := L'.paths L h₀ h₁ p rte hp
  exact square_of_cuts d e r s hr hs rte hZ hV.toLisseCohomology
    C.faceSquare C.starSquare (Cell.Along.singleCart a) (Cell.Along.singleCart b)
    (C.faceLift τ₀ h₀) (C.faceLift τ h₁) L.starLift L'.starLift
    _ _ face star l l' (endLeg V _) (endLeg V _) m m' c c' n z w hz
    (read_of_radial a b d C q hV c R h₀ L l _ m n z)
    (read_of_radial a b e C q hV c' R' h₁ L' l' _ m' n z)

end SectionConjecture.LogBound.PlaneAnchor.Transport
