import SectionConjecture.LogBound.CurveAnchor.Quotient
import SectionConjecture.LogBound.CurveAnchor.Strict
import SectionConjecture.LogBound.CurveAnchor.Through

/-!
# Arithmetic comparison along a strict section

The quotient transport on the section agrees with the full arithmetic transport along
the pushed rays. This proves C2.13–15 of issue #3515, supplying the middle leg of `through`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection

namespace StrictSection

/-- Moving the face endpoints of pushed rays preserves their arithmetic transport. -/
private lemma push_tr [Current] {S D W U : Hall}
    {E₀ : Edge S.A W.A} {E : Edge D.A U.A}
    {g : Hom S D} {k : Pass W U} (h : Strict E₀ E g k)
    {n : Type} [Fintype n] [DecidableEq n] (X : ArithmeticSystem 2 U n)
    {x y : S.Pt} (a : MarkedRay W E₀ x.toRingHom)
    (b : MarkedRay W E₀ y.toRingHom) (r : S.Route x y)
    {x' y' : D.Pt} (hx : g.pt x = x') (hy : g.pt y = y') :
    let a' := cast (congrArg (fun p : D.Pt ↦ MarkedRay U E p.toRingHom) hx) (h.push a)
    let b' := cast (congrArg (fun p : D.Pt ↦ MarkedRay U E p.toRingHom) hy) (h.push b)
    X.tr (a'.lift 1) (b'.lift 1) (a'.up b' (g.send hx hy r)) =
      (X.pull k).tr (a.lift 1) (b.lift 1) (a.up b r) := by
  cases hx
  cases hy
  dsimp only
  erw [ArithmeticSystem.pull_tr, h.up]
  rfl

end StrictSection

/-- The arithmetic comparison on the section, with the two pushed rays
in their prescribed face markings. This is the middle leg of through. -/
theorem Strict.section_ar [Current] {S D W U : Hall}
    {E₀ : Edge S.A W.A} {E : Edge D.A U.A}
    {ι : Pass S D} {π : Pass D S} {k : Pass W U}
    (h : Strict E₀ E ι.toHom k) (hi : π.comp ι = Pass.id S)
    {n y : Type} [Fintype n] [DecidableEq n] [Fintype y] [DecidableEq y]
    (X : ArithmeticSystem 2 U n) (Y : Panel 2 S y)
    (R : Rays E₀ (X.pull k) y) (hY : Y.toArithmeticSystem = R.system)
    (Q : S.Mark → Matrix y n ℚ)
    (hQ : ∀ u, (Q u).map (algebraMap ℚ ℚ_[2]) = R.q u)
    (u v : S.Mark) (r : S.Route (S.loc u) (S.loc v)) :
    Agrees (e := E) (s := ι.lift u) (t := ι.lift v) X (Y.pull π).toArithmeticSystem
      (cast (congrArg (fun p : D.Pt => MarkedRay U E p.toRingHom) (ι.loc_lift u).symm)
        (h.push (x := S.loc u) (R.a u)))
      (cast (congrArg (fun p : D.Pt => MarkedRay U E p.toRingHom) (ι.loc_lift v).symm)
        (h.push (x := S.loc v) (R.a v)))
      (Q u) (Q v) (ι.sendLift u v r) := by
  have ht : (Y.toArithmeticSystem.pull π).pull ι = R.system := by
    rw [← ArithmeticSystem.pull_comp, hi, ArithmeticSystem.pull_id, hY]
  have hr := congrArg (fun Z : ArithmeticSystem 2 S y ↦ (Z.tr u v r).val) ht
  have hs := StrictSection.push_tr h X (R.a u) (R.a v) r
    (ι.loc_lift u).symm (ι.loc_lift v).symm
  unfold Agrees
  rw [hQ u, hQ v]
  change (((Y.toArithmeticSystem.pull π).pull ι).tr u v r).val * R.q u = _
  rw [hr]
  erw [hs]
  exact R.system_ar u v r

end SectionConjecture.LogBound.CurveAnchor
