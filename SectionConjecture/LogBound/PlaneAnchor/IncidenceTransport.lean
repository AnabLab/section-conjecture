import SectionConjecture.LogBound.PlaneAnchor.CompareMarking

/-!
# Integral incidence comparison on one marked fibre

For C2.16a of #2721 and doubt 6 of #3672. Start with the integral class
on the singular curve, before rationalizing. Use the standard cartesian
legs of the incidence maps on the whole arithmetic route.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
open CompareMarking

/-- One integral column works on every reduction and along every
arithmetic route. The two images are compared in the full incidence cone. -/
theorem incidence_transport [ConnectingMapLaws]
    {H : Hall} {W X Z : Cell (SchFT H.A)} (u : W ⟶ X) (v : W ⟶ Z)
    (hW : LisseCohomology W) (hX : LisseCohomology X) (hZ : LisseCohomology Z)
    (s : H.Mark)
    (hu : Function.Bijective (Cell.pullB (H.seat (H.loc s)) ℤ 1 u))
    (z : Z.HB (H.seat (H.loc s)) ℤ 1) :
    let x := H.seat (H.loc s)
    ∃! a : X.HB x ℤ 1,
      Cell.pullB x ℤ 1 u a = Cell.pullB x ℤ 1 v z ∧
      (∀ (R : Type) [CommRing R],
        Cell.pullB x R 1 u (X.castB x 1 ℤ R a) =
          Cell.pullB x R 1 v (Z.castB x 1 ℤ R z)) ∧
      ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (t : H.Mark) (q : H.Route (H.loc s) (H.loc t)),
        let A := routes u s
        let B := routes v s
        let D := routes u t
        let E := routes v t
        (D.pull p 1).f n ((hX.transportTower p 1 A.r D.r q).f n (etLiftZ p 1 A.r a n)) =
        (E.pull p 1).f n ((hZ.transportTower p 1 B.r E.r q).f n (etLiftZ p 1 B.r z n)) := by
  dsimp only
  obtain ⟨a, ha⟩ := hu.2 (Cell.pullB _ ℤ 1 v z)
  refine ⟨a, ⟨ha, fun R _ => ?_, fun p _ n t q => ?_⟩,
    fun b hb => hu.1 (hb.1.trans ha.symm)⟩
  · -- Change of coefficients commutes with both pullbacks.
    rw [Cell.castB_apply, Cell.castB_apply, ← Cell.postS_pullS, ← Cell.postS_pullS, ha]
  · -- At each finite level, move both transports to `W`, where the two legs coincide.
    have key {Y : Cell (SchFT H.A)} (f : W ⟶ Y) (hY : LisseCohomology Y)
        (y : Y.HB (H.seat (H.loc s)) ℤ 1) :
        ((routes f t).pull p 1).f n
            ((hY.transportTower p 1 (routes f s).r (routes f t).r q).f n
              (etLiftZ p 1 (routes f s).r y n)) =
          (hW.transportTower p 1 (routes f s).l (routes f t).l q).f n
            (etLiftZ p 1 (routes f s).l (Cell.pullB _ ℤ 1 f y) n) := by
      have e := congrArg (fun g => g.f n (etLiftZ p 1 (routes f s).r y n))
        (ConnectingMapLaws.pull_ar p 1 hW hY q (routes f s) (routes f t))
      refine e.symm.trans ?_
      change (hW.transportTower p 1 (routes f s).l (routes f t).l q).f n
          (((routes f s).pull p 1).lim (etLiftZ p 1 (routes f s).r y) n) = _
      rw [(ConnectingMapLaws.pull_cmp p 1 (routes f s)).integral y]
    -- The left legs of the two canonical routes are the same leg of `W`.
    rw [key u hX a, key v hZ z, ha]
    rfl

end SectionConjecture.LogBound.PlaneAnchor.Relative
