import SectionConjecture.LogBound.PlaneAnchor.BandLift
import SectionConjecture.LogBound.PlaneAnchor.StripRoute

/-!
# The horizontal leg and the full turn on the multiplier
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open CurveAnchor Set Filter Topology
open scoped unitInterval

variable {D U J : Hall} {A : Type} [CommRing A]
    {e : Edge D.A U.A} {δ : e.A} {c : J.Pt → A →+* ℂ} {g : A →+* e.A}
    {eval : D.Pt → ℂ → A →+* ℂ} {s t : D.Pt}
    {a : MarkedRay U e s.toRingHom} {b : MarkedRay U e t.toRingHom}
    {C : StripChart e δ c g eval} {x : FaceRay e δ g eval a} {y : FaceRay e δ g eval b}
    {p : Path s t} (B : Band C x y p)

/-- Rescale a rectangle of the given edge to bridges at every short cut.
The same input is used for the horizontal leg and for inertia. -/
def BridgeLaw (e : Edge D.A U.A) : Prop :=
  ∀ {s t : D.Pt} (a : MarkedRay U e s.toRingHom) (b : MarkedRay U e t.toRingHom)
    (p : Path s t) (l : I × I → (e.A →+* ℂ)) (z : I × I → ℂ) {ε : I},
    0 < ε → ContinuousOn l {v | v.2 < ε} → ContinuousOn z {v | 0 < v.2 ∧ v.2 < ε} →
    (∀ i, l (i, 0) = (p i).toRingHom.comp e.base) →
    (∀ j, 0 < j → j < ε →
      l (0, j) = a.ray.point j ∧ l (1, j) = b.ray.point j ∧
      z (0, j) = a.ray.z j ∧ z (1, j) = b.ray.z j) →
    (∀ i j, 0 < j → j < ε → Puiseux.q (z (i, j)) = l (i, j) e.t) →
    ∀ᶠ r in 𝓝[>] (0 : I), ∀ hr : 0 < r, ∃ m : I → Ray e.A,
      Bridge e p m ∧ m 0 = (cut a r hr).ray ∧ m 1 = (cut b r hr).ray ∧
      ∀ i, (m i).point 1 = l (i, r)

namespace Band

theorem start_bridge (bridge : BridgeLaw e) :
    ∀ᶠ r in 𝓝[>] (0 : I), ∀ hr : 0 < r, ∃ m : I → Ray e.A,
      Bridge e p m ∧ m 0 = (cut a r hr).ray ∧ m 1 = (cut b r hr).ray ∧
      ∀ i, (m i).point 1 = B.start (i, r) := by
  refine bridge a b p B.start (stripLog a.ray.z b.ray.z) B.pos B.start_cont ?_ B.start_zero ?_ ?_
  · intro v hv
    exact (continuousAt_stripLog
      (a.runs.arg.mono (fun _ h => ray_ne a h))
      (b.runs.arg.mono (fun _ h => ray_ne b h)) hv.1).continuousWithinAt
  · intro j _ hj
    exact ⟨(B.start_ends j hj).1, (B.start_ends j hj).2, by simp [stripLog], by simp [stripLog]⟩
  · intro i j hj hε
    exact (q_stripLog _ _ hj).trans (C.time _ (B.inside_zero (i,j) hε)).symm

/-- The ambient point at angle i and height j along the left edge. -/
def rotation (v : I × I) : e.A →+* ℂ :=
  C.ambient (B.u (0, v.2), stripTime a.ray.z b.ray.z (0, v.2) * Puiseux.q (v.1 : ℝ))

/-- The parameter logarithm before division by the multiplier. -/
def rotationLog (a : MarkedRay U e s.toRingHom) (v : I × I) : ℂ :=
  a.ray.z v.2 + (v.1 : ℝ)

/-- Read the rotating ambient point in the same plane coordinates as the strip. -/
theorem rotation_coord (i j : I) (hj : j ∈ Ioo 0 B.ε) :
    (B.rotation (i, j)).comp g =
      eval (B.u (0, j)).1 (turnTime (stripTime a.ray.z b.ray.z)
        (fun v => (B.u v).2) ((0, j), i)) :=
  C.coord _ (B.inside (0, j) hj.2 i)

/-- Apply the strip rescaling criterion to the constant face path with
the two prescribed logarithms of the original and turned rays. -/
theorem rotation_bridge (bridge : BridgeLaw e) :
    ∀ᶠ r in 𝓝[>] (0 : I), ∀ hr : 0 < r, ∃ m : I → Ray e.A,
      Bridge e (Path.refl s) m ∧ m 0 = (cut a r hr).ray ∧ m 1 = (cut (turned a) r hr).ray ∧
      ∀ i, (m i).point 1 = B.rotation (i, r) := by
  refine bridge a (turned a) (Path.refl s) B.rotation (rotationLog a) B.pos ?_ ?_ ?_ ?_ ?_
  · have cl : Continuous (fun v : I × I => ((0 : I), v.2)) :=
      continuous_const.prodMk continuous_snd
    have ci : Continuous (fun v : I × I => ((v.1 : ℝ) : ℂ)) := by fun_prop
    exact C.cont.comp ((B.u.continuous.comp cl).prodMk
      ((B.cont.comp cl).mul (Puiseux.continuous_q.comp ci))).continuousOn
      (fun v hv => B.inside (0, v.2) hv v.1)
  · have cz : ContinuousOn a.ray.z (Ioi 0) :=
      a.runs.arg.mono fun _ hj => ray_ne a hj
    have ci : Continuous (fun v : I × I => ((v.1 : ℝ) : ℂ)) := by fun_prop
    exact (cz.comp continuous_snd.continuousOn (fun _ h => h.1)).add ci.continuousOn
  · intro i
    simp [rotation, B.bottom, stripTime, C.base]
  · intro j _ hj
    have hi := B.inside (0, j) hj 1
    have hq : Puiseux.q 0 = 1 := by simp [Puiseux.q]
    simp [B.left, (strip_ends a b j).1] at hi
    simp [rotation, rotationLog, turned, Ray.turn, B.left, (strip_ends a b j).1,
      hq, C.on_ray x j hi]
  · intro i j hj hε
    refine Eq.trans ?_ (C.time _ (B.inside (0, j) hε i)).symm
    dsimp only [rotationLog]
    rw [Puiseux.q_add, (strip_ends a b j).1, a.runs.exp j (ray_ne a hj)]

end Band

end SectionConjecture.LogBound.PlaneAnchor.Transport
