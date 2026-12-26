import OAI.AlgebraicGeometry.ZilberPink.Jacobi.InductionCriterion

/-!
# Change of a marked boundary by a strict square

Use a square of edges without assuming that the source ambient
ring itself comes from a Hall. The lift on the punctured part and
the whole logarithm of the parameter are retained.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients

variable {H U D W : Hall} {e : Edge H.A U.A} {E : Edge D.A W.A}

/-- A strict square with specified maps on the face and the marked open. -/
structure Strict (e : Edge H.A U.A) (E : Edge D.A W.A) (g : Hom H D) (p : Pass U W) where
  q : e.Square E
  strict : q.e = 1
  face : q.face = g.ψ
  out : q.openMap = p.ψ

namespace Strict
variable {g : Hom H D} {p : Pass U W} (h : Strict e E g p)
  {x y : H.Pt} (a : MarkedRay U e x.toRingHom) (b : MarkedRay U e y.toRingHom)

private lemma param : h.q.ambient E.t = e.t := by rw [h.q.power, h.strict, pow_one]

private lemma finish (u : U.Mark) :
    (U.eval u).comp h.q.openMap = W.eval (p.lift u) := by
  rw [h.out]
  exact congrArg (forget W) (p.loc_lift u).symm

private lemma wet (u : U.Mark) :
    ((U.eval u).comp e.loc).comp h.q.ambient = (W.eval (p.lift u)).comp E.loc := by
  rw [RingHom.comp_assoc, ← h.q.onOpen, ← RingHom.comp_assoc, h.finish]

/-- Map a ray through the square leaving its logarithm unchanged. -/
def push : MarkedRay W E (g.pt x).toRingHom where
  ray := ⟨compC h.q.ambient ∘ a.ray.point, a.ray.z⟩
  lift := p.lift ∘ a.lift
  cont := p.lift.continuous.comp_continuousOn a.cont
  loc i hi := by
    change (a.ray.point i).comp h.q.ambient = _
    rw [a.loc i hi, h.wet]
    rfl
  runs := {
    start := by
      change (a.ray.point 0).comp h.q.ambient = _
      rw [a.runs.start, RingHom.comp_assoc, ← h.q.onFace, h.face]
      rfl
    finish := by
      change (a.ray.point 1).comp h.q.ambient = _
      rw [a.runs.finish, h.wet]
      rfl
    cont := (compC h.q.ambient).continuous.comp a.runs.cont
    arg := a.runs.arg.mono (by
      change {i | a.ray.point i (h.q.ambient E.t) ≠ 0} ⊆ _
      rw [h.param])
    exp i := by
      change a.ray.point i (h.q.ambient E.t) ≠ 0 → _ = a.ray.point i (h.q.ambient E.t)
      rw [h.param]
      exact a.runs.exp i
  }

private lemma sends : h.q.Sends a.ray (h.push a).ray :=
  ⟨fun _ => rfl, fun _ _ => by rw [h.strict, Nat.cast_one, mul_one]; rfl⟩

private lemma sends_face (x : H.Pt) : x.toRingHom.comp h.q.face = (g.pt x).toRingHom :=
  congrArg x.toRingHom.comp h.face

variable [Current]

/-- Tangential transport commutes with the prescribed marked maps. -/
theorem up (r : H.Route x y) :
    p.sendLift _ _ (a.up b r) = (h.push a).up (h.push b) (g.send rfl rfl r) := by
  refine Eq.trans ?_ ((h.q.send_up a.runs b.runs (h.push a).runs (h.push b).runs
    (h.sends_face _) (h.sends_face _) (h.finish _) (h.finish _) (h.sends a) (h.sends b) r).trans ?_)
  · exact send_congr h.out.symm (congrArg (forget W) (p.loc_lift _).symm)
      (congrArg (forget W) (p.loc_lift _).symm) _ _ _
  exact congrArg ((h.push a).up (h.push b)) (send_congr h.face _ _ rfl rfl _)

/-- A single turn maps to a single turn. -/
theorem inertia :
    p.sendLift _ _ a.inertia = (h.push a).inertia := by
  have tt : h.q.Sends (a.ray.turn 1) ((h.push a).ray.turn 1) :=
    ⟨fun _ => rfl, fun _ _ => by rw [h.strict, Nat.cast_one, mul_one]; rfl⟩
  refine Eq.trans ?_ ((h.q.send_up a.runs (a.runs.turn 1)
    (h.push a).runs ((h.push a).runs.turn 1)
    (h.sends_face _) (h.sends_face _) (h.finish _) (h.finish _) (h.sends a) tt (.refl _)).trans ?_)
  · exact send_congr h.out.symm (congrArg (forget W) (p.loc_lift _).symm)
      (congrArg (forget W) (p.loc_lift _).symm) _ _ _
  rw [send_refl]
  rfl

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {J : Hall} (L : Coeff J n) (Y : Panel 2 H m)

/-- A link over the larger open can be read on the original open
with the composite marking. -/
def link (l : Pass W J) (d : Link E (L.pull l) g Y) :
    Link e (L.pull (l.comp p)) (Hom.id H) Y where
  dR := d.dR
  filt := d.filt
  β s a := d.β s (h.push (x := H.loc s) a)
  onto s a := d.onto s (h.push (x := H.loc s) a)
  ar s t a b r := by
    have e₁ := d.ar s t (h.push (x := H.loc s) a) (h.push (x := H.loc t) b) r
    erw [← h.up (x := H.loc s) (y := H.loc t) a b r] at e₁
    rw [Hom.id_send]
    rw [Coeff.pull_toArithmeticSystem, ArithmeticSystem.pull_tr, Pass.comp_sendLift]
    exact e₁
  cmp s a := d.cmp s (h.push (x := H.loc s) a)
  turn s a T ht := by
    apply d.turn s (h.push (x := H.loc s) a) T
    erw [← h.inertia (x := H.loc s) a]
    rw [Coeff.pull_toArithmeticSystem, ArithmeticSystem.pull_tr, Pass.comp_sendLift] at ht
    exact ht

end Strict
end SectionConjecture.LogBound.CurveAnchor
