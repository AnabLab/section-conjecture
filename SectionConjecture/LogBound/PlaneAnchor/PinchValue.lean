import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
import OAI.NumberTheory.Transcendence.Geo.Betti.Path

/-!
# The graph boundary on a loop through a pinch

A path on a normalization `C` which joins two marked points becomes a loop on the curve `Z` in
which the two points are glued. If the pullback of a class on `Z` to the cone of the difference of
the two points is the boundary of a constant `c`, then the class takes the value `c` on the loop.

On cochains, `PinchValue.exists_primitive` turns the equation in the cone into a primitive `b` on
`C` of the pulled back cocycle, with `b(target) - b(source) = c`. Evaluation on the path gives the
result. This is step C2.16b of the plan on issue #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence

namespace PinchValue

universe v u w

/-- A cocycle on `Z` whose pullback to the cone of `f - g` represents the boundary of the class of
`y` has a primitive on `C` whose difference along `f` and `g` is `y`. The signs are those of
`Cx.fiber`: the boundary of `y` is represented by `(0, -y)`. -/
theorem exists_primitive {D : Type u} [Category.{v} D] (P : Dᵒᵖ ⥤ Cx.{w}) {B C Z : D}
    (f g : B ⟶ C) (π : C ⟶ Z)
    (h : (Cell.singleMap f - Cell.singleMap g) ≫ Cell.singleMap π = 0)
    (hB : Subsingleton ((P.obj (.op B)).E (0 - 1)))
    {z : ((Cell.single Z).coh P).E 1} (hz : ((Cell.single Z).coh P).Cycle z)
    {y : (P.obj (.op B)).E 0} (hy : (P.obj (.op B)).Cycle y)
    (e : (Cell.pull P (Cell.coneDesc _ (Cell.singleMap π) h)).H 1
        (((Cell.single Z).coh P).cl z) =
      Cell.coneδ P (Cell.singleMap f - Cell.singleMap g) (zero_add 1)
        ((Cell.cohSingleIso P B).inv.H 0 ((P.obj (.op B)).cl y))) :
    ∃ b : (P.obj (.op C)).E 0,
      (P.obj (.op C)).d (zero_add 1) b = (P.map π.op).f 1 (z.val () 1) ∧
      (P.map f.op).f 0 b - (P.map g.op).f 0 b = y := by
  have hy' := hy.map (Cell.cohSingleIso P B).inv
  have e' := congrArg ((Cell.cohConeIso P (Cell.singleMap f - Cell.singleMap g)).hom.H 1) e
  rw [Cell.cohConeIso_coneδ, Cx.Hom.H_cl _ hz, Cx.Hom.H_cl _ (hz.map _), Cx.Hom.H_cl _ hy,
    Cx.fiber.δ_cl (zero_add 1) hy',
    Cx.cl_eq_cl ((hz.map _).map _) (Cx.fiber.cycle_δ_mk (zero_add 1) hy'),
    Cx.bdry_iff (zero_add 1)] at e'
  obtain ⟨b, hb⟩ := e'
  refine ⟨(Cx.fiber.fst b).val () 0, ?_, ?_⟩
  · have h1 := congrArg (fun t => Cell.Cochain.val (Cx.fiber.fst t) () 1) hb
    simpa [Cell.val_d' (zero_add 1) _ _ (zero_add 1), Cell.val_pull] using h1
  · have h0 : (Cx.fiber.snd b).val () (-1) = 0 := hB.elim _ _
    have hl : (Cx.fiber.snd ((Cell.cohConeIso P (Cell.singleMap f - Cell.singleMap g)).hom.f 1
        ((Cell.pull P (Cell.coneDesc _ (Cell.singleMap π) h)).f 1 z))).val () 0 = 0 := by
      refine (Cell.val_snd_cohConeIso P (A := Cell.single B) _ _ () 0).trans ?_
      simp [Cell.val_pull]
    have h2 := congrArg Cx.fiber.snd hb
    rw [Cx.fiber.snd_d, map_sub, Cx.fiber.snd_mk] at h2
    have h3 := congrArg (fun t => Cell.Cochain.val t () 0) h2
    simpa [Cell.val_d, Cell.val_pull, h0, hl] using h3

end PinchValue

/-- The loop lifts on the normalization from the negative branch to the
positive branch. With incidence dPos − dNeg it reads δ(c) as c.
For the Legendre cubic these branches are −i and +i in that order. -/
theorem pinch_value {S : Scheme.{0}} {C Z : SFT S}
    (s : S.pt ℂ) (R : Type) [Ring R] (dPos dNeg : SFT.base S ⟶ C) (π : C ⟶ Z)
    (h : (Cell.singleMap dPos - Cell.singleMap dNeg) ≫ Cell.singleMap π = 0)
    (p : Path (dNeg.an s (SFT.basePt s)) (dPos.an s (SFT.basePt s)))
    {z : Z.pt s} (q : Path z z) (lift : ∀ u, q u = π.an s (p u))
    (v : (Cell.single Z).HB s R 1) (c : R)
    (hv : Cell.pullB s R 1 (Cell.coneDesc _ (Cell.singleMap π) h) v =
      Cell.δB s R (Cell.singleMap dPos - Cell.singleMap dNeg) (zero_add 1)
        (Cell.unitB s R c)) :
    Betti.loopValue q (Cell.singleB s R 1 Z v) = c := by
  obtain ⟨z', hz, rfl⟩ := Cx.cl_surj v
  have : Subsingleton ((Betti.cochain R ((SFT.base S).pt s)).E (0 - 1)) :=
    Betti.isGE _ (by decide)
  have hu : Cell.unitB s R c = (Cell.cohSingleIso (Betti.via (SFT.anFunctor s) R) _).inv.H 0
      ((Betti.cochain R ((SFT.base S).pt s)).cl (Betti.aug _ c)) :=
    (Cell.singleB s R 0 _).injective
      ((Cell.singleB_unitB s R c).trans (Cx.iso_inv_hom_H_apply _ _).symm)
  rw [hu] at hv
  obtain ⟨b, hb, hc⟩ := PinchValue.exists_primitive (Betti.via (SFT.anFunctor s) R)
    dPos dNeg π h this hz (Betti.cycle_aug c) hv
  have hs : Cell.singleB s R 1 Z (((Cell.single Z).coh (Betti.via (SFT.anFunctor s) R)).cl z') =
      (Betti.cochain R (Z.pt s)).cl (z'.val () 1) := Cx.Hom.H_cl _ hz
  have hz1 : (Betti.cochain R (Z.pt s)).Cycle (z'.val () 1) :=
    hz.map (Cell.cohSingleIso (Betti.via (SFT.anFunctor s) R) Z).hom
  have hb' : (Betti.cochain R (C.pt s)).d (by decide) b =
      (Betti.pull R (π.an s)).f 1 (z'.val () 1) := hb
  calc Betti.loopValue q (Cell.singleB s R 1 Z _)
      = Betti.pathEval q (z'.val () 1) := by rw [hs, Betti.loopValue_cl q hz1]
    _ = Betti.pathEval (p.map (π.an s).continuous) (z'.val () 1) := by
        rw [Betti.pathEval_congr (q := p.map (π.an s).continuous) lift]
    _ = Betti.evalZero b (dPos.an s (SFT.basePt s)) -
          Betti.evalZero b (dNeg.an s (SFT.basePt s)) :=
        (congrArg (Betti.pathEval p) hb').symm.trans (Betti.pathEval_d p b)
    _ = c := congrArg (fun t => Betti.evalZero t (SFT.basePt s)) hc

end SectionConjecture.LogBound.PlaneAnchor.Relative
