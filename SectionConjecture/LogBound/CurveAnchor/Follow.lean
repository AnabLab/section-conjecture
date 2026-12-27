import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Diagram

/-!
# Following a marking along a tangential route

A projected route may admit a marking different at both ends from
the given ones. Track the two endpoint shifts in the transport law.
A square of edges lets us construct the interpolating rays in a
simpler ambient chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Matrix
open scoped unitInterval

variable {J : Hall} {s t : J.Mark}

/-- The specified marking lifts an analytic representative of a route. -/
def Follows (J : Hall) {s t : J.Mark} (r : J.Route (J.loc s) (J.loc t)) (m : I → J.Mark) : Prop :=
  Continuous m ∧ ∃ q : Path (J.loc s) (J.loc t), r = J.sail ⟦q⟧ ∧ ∀ i, q i = J.loc (m i)

private lemma same_path {x y u v : J.Pt} (h : x = u) (k : y = v)
    (a : Path x y) (b : Path u v) (e : ∀ i, a i = b i) :
    (J.sail ⟦a⟧).trans (J.dock k) = (J.dock h).trans (J.sail ⟦b⟧) := by
  subst u v
  have he : a = b := Path.ext (funext e)
  subst b
  rw [Hall.dock_rfl, Hall.dock_rfl, Site.FPath.trans_refl, Site.FPath.refl_trans]

/-- Under continuous continuation the change to the final marking
times the transport equals the change to the initial marking. -/
theorem Follows.shifts {r : J.Route (J.loc s) (J.loc t)} {m : I → J.Mark}
    (h : Follows J r m) {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]
    (V : ArithmeticSystem p J n) (a : J.loc s = J.loc (m 0)) (b : J.loc t = J.loc (m 1)) :
    GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) (V.shift t _ b) * V.tr s t r =
      GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) (V.shift s _ a) := by
  obtain ⟨hc, q, rfl, eq⟩ := h
  let w : Path (m 0) (m 1) := ⟨⟨m,hc⟩, rfl, rfl⟩
  have d := congrArg (V.tr s (m 1)) (same_path a b q (w.map J.loc.continuous) eq)
  erw [V.tr_trans _ t _, V.tr_trans _ (m 0) _, V.tr_sail _ _ ⟦w⟧, V.tr_dock,
    V.tr_dock, one_mul] at d
  exact d

variable {D U : Hall} {e : Edge D.A U.A} {x y : D.Pt}
    {W : Type} [CommRing W] {E : Edge D.A W}

private lemma finish (F : e.Square E)
    (a : MarkedRay U e x.toRingHom) {u : W →+* ℂ} {l : Ray E.A}
    (h : F.Sends a.ray l) (k : E.Runs l x.toRingHom u) :
    (U.eval (a.lift 1)).comp F.openMap = u := by
  apply E.loc_ext
  rw [RingHom.comp_assoc, F.onOpen, ← RingHom.comp_assoc, ← a.runs.finish, h.point, k.finish]

/-- A single family over a face path is sufficient. It can live
on any auxiliary edge with the same face, provided the open map
factors and the square sends the endpoint rays to the given ones. -/
theorem follows_of_square [Current] (a : MarkedRay U e x.toRingHom)
    (b : MarkedRay U e y.toRingHom) (p : Path x y)
    (f : Pass U J) (F : e.Square E) (face : F.face = RingHom.id _)
    (g : J.A →+* W) (proj : F.openMap.comp g = f.ψ)
    (l : I → Ray E.A) (q : I → W →+* ℂ) (m : I → J.Mark)
    (h : F.Sends a.ray (l 0)) (k : F.Sends b.ray (l 1))
    (runs : ∀ i, E.Runs (l i) (p i).toRingHom (q i))
    (fam : E.Family l) (cq : Continuous q)
    (cm : Continuous m) (eq : ∀ i, (q i).comp g = J.eval (m i)) :
    Follows J (f.sendLift _ _ (a.up b (D.sail ⟦p⟧))) m := by
  have h0 : E.Runs (l 0) x.toRingHom (q 0) := by simpa only [p.source] using runs 0
  have h1 : E.Runs (l 1) y.toRingHom (q 1) := by simpa only [p.target] using runs 1
  have gx (z : D.Pt) : z.toRingHom.comp F.face = z.toRingHom := by rw [face]; rfl
  have a0 := finish F a h h0
  have b1 := finish F b k h1
  let w : Path (q 0) (q 1) := ⟨⟨q,cq⟩, rfl, rfl⟩
  have t := F.send_up a.runs b.runs h0 h1 (gx x) (gx y) a0 b1 h k (D.sail ⟦p⟧)
  have id_eq := (send_congr face (gx x) (gx y) rfl rfl (D.sail ⟦p⟧)).trans (send_id _)
  have epath := E.up_sail h0 h1 (p.map (forget D).continuous) w l rfl rfl runs fam
  erw [sail_forget D p] at epath
  erw [id_eq, epath] at t
  have atEnd (i : I) (s : U.Mark) (u : (U.eval s).comp F.openMap = q i) :
      J.loc (f.lift s) = J.loc (m i) := by
    apply Sol.ext
    have d := eq i
    rw [← u, RingHom.comp_assoc, proj] at d
    rw [f.loc_lift]
    exact fun j => RingHom.congr_fun d j
  let z : Path (J.loc (f.lift (a.lift 1))) (J.loc (f.lift (b.lift 1))) :=
    ⟨⟨fun i => J.loc (m i), J.loc.continuous.comp cm⟩,
      (atEnd 0 _ a0).symm, (atEnd 1 _ b1).symm⟩
  refine ⟨cm, z, ?_, fun _ => rfl⟩
  have l0 : (q 0).comp g = J.eval (f.lift (a.lift 1)) :=
    (eq 0).trans (congrArg (forget J) (atEnd 0 _ a0).symm)
  have l1 : (q 1).comp g = J.eval (f.lift (b.lift 1)) :=
    (eq 1).trans (congrArg (forget J) (atEnd 1 _ b1).symm)
  have T := send_send F.openMap a0 b1 g l0 l1 (a.up b (D.sail ⟦p⟧))
  refine Eq.trans (send_congr proj.symm (congrArg (forget J) (f.loc_lift _).symm)
    (congrArg (forget J) (f.loc_lift _).symm) _ _ _) (T.symm.trans ?_)
  erw [t, ← sail_forget J z]
  exact send_sail g l0 l1 w (z.map (forget J).continuous) eq

end SectionConjecture.LogBound.CurveAnchor
