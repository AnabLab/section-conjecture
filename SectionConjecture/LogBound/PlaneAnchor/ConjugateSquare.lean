import SectionConjecture.LogBound.PlaneAnchor.RadialSweep
import SectionConjecture.LogBound.PlaneAnchor.RaySquare
import SectionConjecture.LogBound.PlaneAnchor.FirstValue

/-!
# Finite comparison across a conjugation of the marked central fibre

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

/-- The conjugation square, given the construction of a pointed étale
component over every affine chart through the first mark. -/
theorem conjugate_square [IsProper M.π] (q : Sp F.A ⟶ Sp ℚ) [IsSFT q]
    (component : ∀ {B : Type} [CommRing B] (f : F.A →+* B) [Etale (Sp.map f)]
      (u : B →+* ℂ), u.comp f = x.toRingHom.comp F.base →
        Nonempty (EtaleEdgeChart F f x.toRingHom u))
    (hZ : LisseCohomology (Cell.single Z)) (hV : CompatibleCohomology (Cell.single V))
    (l : (Cell.single Z).Leg (S.port x)) (l' : (Cell.single Z).Leg (S.port y))
    (m : (Cell.single V).Leg (J.port (J.loc (d.lift 1))))
    (m' : (Cell.single V).Leg (J.port (J.loc (e.lift 1))))
    (c : C(V.pt (J.seat (J.loc (d.lift 1))), Z.pt (S.seat x)))
    (c' : C(V.pt (J.seat (J.loc (e.lift 1))), Z.pt (S.seat y)))
    (H : ∀ᶠ r in 𝓝[>] (0 : I), ∀ hr : 0 < r, Nonempty (RadialSweep a b (cut d r hr) r d c))
    (H' : ∀ᶠ s in 𝓝[>] (0 : I), ∀ hs : 0 < s, Nonempty (RadialSweep a b (cut e s hs) s e c'))
    (τ : ℂ →+* ℂ) (h : τ.comp x.toRingHom = y.toRingHom)
    (n : ℕ) (w : l.cell.Het (ZMod (2 ^ n)) 1) :
    hV.transportHet (2 ^ n) 1 m m' (d.up e (via τ h)) (level l m c 1 (2 ^ n) w) =
      level l' m' c' 1 (2 ^ n) (hZ.transportHet (2 ^ n) 1 l l' (via τ h) w) := by
  obtain ⟨B, iB, f, hf, u, hu, z, hz⟩ := first_value a l w
  obtain ⟨C⟩ := component f u hu
  have := nhdsGT_neBot_of_exists_gt ⟨1, (zero_lt_one : (0 : I) < 1)⟩
  have pos : ∀ᶠ r in 𝓝[>] (0 : I), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hr₁, hr₂⟩ :=
    (pos.and (H.and (C.eventually_lifted (.id ℂ) (y := x) rfl d))).exists
  obtain ⟨s, hs, hs₁, hs₂⟩ := (pos.and (H'.and (C.eventually_lifted τ h e))).exists
  obtain ⟨R⟩ := hr₁ hr
  obtain ⟨L⟩ := hr₂ hr
  obtain ⟨R'⟩ := hs₁ hs
  obtain ⟨L'⟩ := hs₂ hs
  obtain ⟨face, star⟩ := L'.paths L h
  exact square_of_cuts d e r s hr hs (via τ h) hZ hV.toLisseCohomology
    C.faceSquare C.starSquare (Cell.Along.singleCart a) (Cell.Along.singleCart b)
    (C.faceLift (y := x) (.id ℂ) rfl) (C.faceLift τ h) L.starLift L'.starLift
    _ _ face star l l' (endLeg V _) (endLeg V _) m m' c c' n z w (hz C)
    (read_of_radial a b d C q hV c R (τ := .id ℂ) rfl L l _ m n z)
    (read_of_radial a b e C q hV c' R' h L' l' _ m' n z)

end SectionConjecture.LogBound.PlaneAnchor.Transport
