import SectionConjecture.LogBound.PlaneAnchor.ConjugateLifts
import SectionConjecture.LogBound.PlaneAnchor.ProbeReturn
import SectionConjecture.LogBound.CurveAnchor.CutTransport

/-!
# A radial probe and the sweep back to the marked endpoint

The geometric data do not refer to an étale chart or to a finite class.
First shorten the ray enough to use the probe, then test the class
transported along its remaining tail on the original loops.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open AlgebraicGeometry CategoryTheory Module
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Betti IteratedPeriods.Etale
open Smoothing Necks CollapseTower CurveAnchor
open scoped unitInterval

variable {S J : Hall} {F : Edge S.A J.A} {x y : S.Pt}
    {M : SchFT F.A} {Z : SchFT S.A} {V : SchFT J.A}
    (a : SFT.Cart (Sp.map F.base) Z M) (b : SFT.Cart (Sp.map F.loc) V M)
    (d : MarkedRay J F y.toRingHom)

def raySegment : C(I, (Sp F.A).pt ℂ) :=
  ⟨fun t => Sp.pt (d.ray.point t), pointSeat.continuous.comp d.runs.cont⟩

theorem raySegment_start : (Sp.map F.base).pt (S.seat y) = raySegment d 0 := by
  change _ = Sp.pt (d.ray.point 0)
  rw [d.runs.start]
  exact seat _ rfl

theorem raySegment_end : (Sp.map F.loc).pt (J.seat (J.loc (d.lift 1))) = raySegment d 1 := by
  change _ = Sp.pt (d.ray.point 1)
  rw [d.runs.finish]
  exact seat _ rfl

/-- A radial homotopy on the closed segment and the same marked loops
on the two fibres of its tail. The long pinch is prescribed. -/
structure RadialSweep (initial : I) (e : MarkedRay J F y.toRingHom)
    (c : C(V.pt (J.seat (J.loc (e.lift 1))), Z.pt (S.seat y))) where
  O : Type
  G : Type
  B : Type
  OC : Type
  OJ : Type
  T : Type
  [top : TopologicalSpace O]
  [topC : TopologicalSpace OC]
  [topJ : TopologicalSpace OJ]
  [topT : TopologicalSpace T]
  [topG : TopologicalSpace (Option G)]
  [finG : Fintype G]
  [decG : DecidableEq G]
  [finB : Fintype B]
  [decB : DecidableEq B]
  t : I
  old : C(O, Z.pt (S.seat y))
  cone : C(Option G × I × Circle, Z.pt (S.seat y))
  node : C(Option G, Z.pt (S.seat y))
  near : C(O, V.pt (J.seat (J.loc (d.lift 1))))
  far : C(O, V.pt (J.seat (J.loc (e.lift 1))))
  neck : C(Option G × I × Circle, V.pt (J.seat (J.loc (d.lift 1))))
  neck' : C(Option G × I × Circle, V.pt (J.seat (J.loc (e.lift 1))))
  short : Pinch old near cone neck node t
  long : Pinch old far cone neck' node t
  fixed : long.f = c
  probe : Probe short M (raySegment d) (b.an (raySegment_end d)) (a.an (raySegment_start d)) T
  iC : C(OC, O)
  iJ : C(OJ, O)
  join : G → Prop
  p : V.pt (J.seat (J.loc (d.lift 1)))
  p' : V.pt (J.seat (J.loc (e.lift 1)))
  loops : Loops B near neck t iC iJ join p
  loops' : Loops B far neck' t iC iJ join p'
  same : loops.Same loops'
  basis : Basis (G ⊕ B ⊕ G) ℚ (cohom ℚ (V.pt (J.seat (J.loc (e.lift 1)))) 1)
  descent : Loops.Descent long.f basis
  dual : ∀ i l, loopValue (loops'.based i) (descent.d l) = if l = i then 1 else 0
  free : Function.Injective (extendH ℤ ℚ (V.pt (J.seat (J.loc (e.lift 1)))) 2)
  sweep : ∀ (ρ : C(I, I)) (γ : Path (J.seat (J.loc (d.lift 1))) (J.seat (J.loc (e.lift 1)))),
    ρ 0 = initial → ρ 1 = 1 → (∀ i, initial ≤ ρ i) → (∀ i, γ i = J.seat (J.loc (e.lift (ρ i)))) →
    Nonempty (Motion (fun z : V.X.pt ℂ => V.π.pt z) γ
      ⟨Subtype.val, continuous_subtype_val⟩ ⟨Subtype.val, continuous_subtype_val⟩
      near far neck neck')


variable [Current] [ArtinKit] {B : Type} [CommRing B] {f : F.A →+* B}
    [Etale (Sp.map f)] {u : B →+* ℂ} (C : EtaleEdgeChart F f x.toRingHom u)

/-- The return along the cut in the original marking reads the same
ambient class as the prescribed collapse. -/
theorem read_of_radial (q : Sp F.A ⟶ Sp ℚ) [IsSFT q]
    (ready : CompatibleCohomology (Cell.single V))
    (c : C(V.pt (J.seat (J.loc (d.lift 1))), Z.pt (S.seat y)))
    {r : I} {hr : 0 < r} (H : RadialSweep a b (cut d r hr) r d c)
    {τ : ℂ →+* ℂ} (h : τ.comp x.toRingHom = y.toRingHom)
    (L : C.Lifted τ (cut d r hr))
    (l : (Cell.single Z).Leg (S.port y))
    (k : (Cell.single V).Leg (J.port (J.loc ((cut d r hr).lift 1))))
    (m : (Cell.single V).Leg (J.port (J.loc (d.lift 1))))
    (n : ℕ) (z : ((Cell.single M).bch (Sp.map f)).Het (ZMod (2 ^ n)) 1) :
    ready.transportHet (2 ^ n) 1 k m ((cut d r hr).up d (.refl _))
        (C.starSquare.value (Cell.Along.singleCart b) L.starLift k z) =
      level l m c 1 (2 ^ n)
        (C.faceSquare.value (Cell.Along.singleCart a) (C.faceLift τ h) l z) := by
  have : IsSFT (Sp.map f) := by constructor
  obtain ⟨ρ, γ, h₀, h₁, hρ, hg, hu⟩ := cut_return d r hr
  obtain ⟨motion⟩ := H.sweep ρ γ h₀ h₁ hρ hg
  let := H.top
  let := H.topC
  let := H.topJ
  let := H.topT
  let := H.topG
  let := H.finB
  let := H.finG
  let := H.decB
  let := H.decG
  rw [← H.fixed]
  exact H.probe.return_value (U := .of (Sp.map f)) (Sp.map f ≫ q) L.lift L.cont
    C.faceSquare C.starSquare
    (C.faceLift τ h) L.starLift ((C.faceLift_fac τ h).trans L.start.symm) L.starLift_fac
    H.same H.descent H.free H.dual ready _ γ hu motion l k m n z

end SectionConjecture.LogBound.PlaneAnchor.Transport
