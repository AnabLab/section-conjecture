import SectionConjecture.LogBound.PlaneAnchor.SectionDock

/-!
# The arithmetic marking of the projected periods
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix CurveAnchor
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped Matrix.Norms.Elementwise Kronecker

variable [Current] {S D W U : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {E : Edge D.A U.A} {E₀ : Edge S.A W.A} {ι : Pass S D} {k : Pass W U}
    {X : Coeff U n} {L : Coeff U (Fin 2)} {F : D.Mark → LinkFrame n}

local notation "ψ" => algebraMap ℚ ℚ_[2]
local notation "φ" => algebraMap ℚ ℂ

variable (A : Family E X L F) (law : SectionLaw n) (hc : Continuous (fun u => (F u).value))
    (h : Strict E₀ E ι.toHom k)
    (R : Rays E₀ ((block X L).toArithmeticSystem.pull k) n)
    (hq : ∀ s, R.q s = (A.M (ι.lift s) (sectionRay h R.a s)).project.map ψ)

include law hc hq in
/-- The shift of the descended arithmetic system is uniquely determined
by its action on the projections in the endpoint markings. -/
theorem Family.shift (s t : S.Mark) (e : S.loc s = S.loc t)
    (g : GL n ℚ) (hg : (F (ι.lift t)).Q = g.val * (F (ι.lift s)).Q) :
    R.shift s t e = g := by
  have he : D.loc (ι.lift s) = D.loc (ι.lift t) := by
    rw [ι.loc_lift, ι.loc_lift, e]
  have hd := R.dock s t e
  rw [section_tr h R.a, show ι.sendLift s t (S.dock e) = D.dock he from
    ι.toHom.send_dock _ _ e, hq t, A.dock law hc he _ _ g hg, ← hq s] at hd
  apply Units.ext
  apply Matrix.map_injective (ψ).injective
  change g.val.map ψ * R.q s = (R.shift s t e).val.map ψ * R.q s at hd
  have eq := congrArg (fun Z => Z * R.i s) hd
  simpa only [Matrix.mul_assoc, R.right s, Matrix.mul_one] using eq.symm

/-- Above each point use one local period expansion, hence one turn,
one regular matrix and one ordered pair of Legendre columns. -/
structure LocalFrames (F : D.Mark → LinkFrame n) : Prop where
  turn : ∀ s t, D.loc s = D.loc t → (F s).D = (F t).D
  matrix : ∀ s t, D.loc s = D.loc t → (F s).U = (F t).U
  left : ∀ s t, D.loc s = D.loc t → (F s).j = (F t).j
  right : ∀ s t, D.loc s = D.loc t → (F s).k = (F t).k
  scale : ∀ s t, D.loc s = D.loc t → (F s).a = (F t).a

omit [Current] in
theorem LocalFrames.projection (Z : LocalFrames F) {s t : D.Mark} (e : D.loc s = D.loc t) :
    (F t).Q = ((F t).g * (F s).g⁻¹).val * (F s).Q := by
  rw [Q, Q, Z.turn s t e, Z.left s t e, Z.right s t e, Z.scale s t e,
    ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel_right]

include law hc hq in
/-- Both the rational changes of the local frame and the projected
period matrix transform by the actual descended shift. -/
theorem Family.marking (Z : LocalFrames F) (s t : S.Mark) (e : S.loc s = S.loc t) :
    let u := F (ι.lift s)
    let v := F (ι.lift t)
    v.g = R.system.shift s t e * u.g ∧
      v.value = (R.system.shift s t e).val.map φ * u.value := by
  have he : D.loc (ι.lift s) = D.loc (ι.lift t) := by
    rw [ι.loc_lift, ι.loc_lift, e]
  have eq := Z.projection he
  have hs := A.shift law hc h R hq s t e _ eq
  dsimp only
  rw [show R.system.shift s t e = _ from hs]
  refine ⟨(inv_mul_cancel_right _ _).symm, ?_⟩
  rw [value, value, eq, Z.matrix _ _ he, A.fixed (ι.lift s), A.fixed (ι.lift t),
    Matrix.map_mul, Matrix.mul_assoc]

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
