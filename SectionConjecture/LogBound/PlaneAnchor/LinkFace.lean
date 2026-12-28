import SectionConjecture.LogBound.PlaneAnchor.LinkTests
import SectionConjecture.LogBound.PlaneAnchor.LinkProjection
import SectionConjecture.LogBound.PlaneAnchor.SectionLegs

/-!
# The link over the full face of the coefficient family

Keep the regular matrices and their residues in the prescribed quotient
frame. At a lifted mark of the section we use exactly the projection
that is used on every other boundary ray.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix LimitFrame CurveAnchor
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FlagInterpolation

variable {S H U : Hall} {n : Type} [DecidableEq n] [Fintype n]

local notation "φ" => algebraMap ℚ ℂ

/-- Data on the face, before taking any incoming ray. The off-diagonal
entry b uses the calibrated Legendre frame. -/
structure Face (Y : Panel 2 H n) (F : H.Mark → LinkFrame n) where
  R : Matrix n n H.A
  b : H.A
  d : n → ℤ
  grades : ∀ j, 0 ≤ d j ∧ d j ≤ 1
  flag : ∀ s, (Y.fiber s).F = push (Y.P s).val (std d)
  weight : ∀ s i,
    (LimitWeight.weight (((F s).D.val - 1).map φ).mulVecLin i).map
      ((F s).g.val.map φ).mulVecLin ≤ (Y.fiber s).W i
  period : ∀ s, (Y.P s).val = (F s).value * put ℂ n 1
  scale : ℂ
  ne : scale ≠ 0
  plane : ∀ s, ((F s).D.val - 1).map φ * (F s).U.val =
    scale • ((F s).U.val * R.map (H.eval s))
  legendre : ∀ s, ((F s).L.val - 1).map φ * (F s).V.val =
    scale • ((F s).V.val * leg (H.eval s b))

variable [Current] {e : Edge H.A U.A} {X : Coeff U n} {L : Coeff U (Fin 2)}
    {F : H.Mark → LinkFrame n}

/-- The comparison, surjectivity and turn equations use the identical
rational projection, including both changes at the endpoints. -/
def Face.link {Y : Panel 2 H n} (Z : Face Y F) (laws : Laws n)
    (hg : (block X L).grade = LimitFrame.grades Z.d)
    (M : ∀ s (a : MarkedRay U e (H.eval s)), (F s).Lift X L a)
    (ar : ∀ s t a b r, Agrees (block X L).toArithmeticSystem Y.toArithmeticSystem
      a b (M s a).project (M t b).project r) :
    Link e (block X L) (Hom.id H) Y := by
  obtain ⟨hp, hf⟩ := project_link Y F Z.R Z.b Z.d Z.grades Z.flag Z.period Z.ne Z.plane Z.legendre
  refine ⟨project Z.R Z.b, ?_, fun s a => (M s a).project,
    fun s a => (M s a).onto laws, ?_, ?_, ?_⟩
  · rw [hg]
    exact hf
  · intro s t a b r
    rw [Hom.id_send]
    exact ar s t a b r
  · intro s a
    rw [← hp]
    exact (M s a).cmp laws
  · intro s a T ht
    obtain ⟨fix, wt⟩ := (M s a).turn laws T ht
    exact ⟨fix, fun k => (wt k).trans (Z.weight s _)⟩

/-- It is enough to transport over the section and along analytic paths.
There is no restriction to paths in the base with the parameters fixed. -/
def Face.link_of_section {Y : Panel 2 S n} {π : Pass H S}
    (Z : Face (Y.pull π) F) (laws : Laws n)
    (hg : (block X L).grade = LimitFrame.grades Z.d)
    (M : ∀ s (a : MarkedRay U e (H.eval s)), (F s).Lift X L a)
    (ι : Pass S H) (w : ∀ u : S.Mark, MarkedRay U e (H.eval (ι.lift u)))
    (mid : ∀ u v r, Agrees (block X L).toArithmeticSystem (Y.pull π).toArithmeticSystem
      (w u) (w v) (M _ (w u)).project (M _ (w v)).project (ι.sendLift u v r))
    (along : ∀ s t a b p, Agrees (block X L).toArithmeticSystem (Y.pull π).toArithmeticSystem
      a b (M s a).project (M t b).project (H.sail p)) :
    Link e (block X L) (Hom.id H) (Y.pull π) :=
  Z.link laws hg M (ar_of_section π ι _ Y (fun s a => (M s a).project) w
    (fun u => (M _ (w u)).project) mid
    (fun s a => along s _ a _) (fun s a => along _ s _ a))

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
