import SectionConjecture.LogBound.PlaneAnchor.StripChart

/-!
# The full turn over a joining strip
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

/-- Simultaneously shrink the height for every position and rotation.
The coefficients of the projected rays may approach the face arbitrarily. -/
theorem StripChart.join (C : StripChart e δ c g eval) (hδ : e.base δ = 1)
    (x : FaceRay e δ g eval a) (y : FaceRay e δ g eval b) (p : Path s t) :
    ∃ q, p.Homotopic q ∧ Nonempty (Band C x y q) := by
  obtain ⟨u, hu, hx⟩ := x
  obtain ⟨v, hv, hy⟩ := y
  subst s t
  obtain ⟨ht, q, l, hq, hl, ha, hb, small⟩ :=
    face_motion u v p a b δ hδ C.region C.opened (fun i => C.face (p i))
  obtain ⟨ε, hε, inside⟩ := nhds_bot_basis.mem_iff.mp small
  refine ⟨q, hq, ⟨⟨l, hl, ha, hb, ht, ε, hε, ?_⟩⟩⟩
  exact fun v hv => inside hv v.1

namespace Band

/-- The chart coordinates at every point of the lifted strip. -/
def atTurn (v : (I × I) × I) : (D.Pt × ℂ) × ℂ :=
  (B.u v.1, stripTime a.ray.z b.ray.z v.1 * Puiseux.q (v.2 : ℝ))

theorem continuous_atTurn : Continuous B.atTurn := by
  have hr : Continuous (fun v : (I × I) × I => ((v.2 : ℝ) : ℂ)) := by fun_prop
  exact (B.u.continuous.comp continuous_fst).prodMk
    ((B.cont.comp continuous_fst).mul (Puiseux.continuous_q.comp hr))

/-- At the start of a turn the full coordinates read the original edge time. -/
theorem inside_zero (v : I × I) (h : v.2 < B.ε) :
    (B.u v, stripTime a.ray.z b.ray.z v) ∈ C.region := by
  simpa [show Puiseux.q 0 = 1 by simp [Puiseux.q]] using B.inside v h 0

/-- At a positive height every rotation lies off the central fibre. -/
theorem off (v : (I × I) × I) (h : 0 < v.1.2) : (B.atTurn v).2 ≠ 0 := by
  change stripTime a.ray.z b.ray.z v.1 * Puiseux.q (v.2 : ℝ) ≠ 0
  rw [← q_stripLog a.ray.z b.ray.z h]
  exact mul_ne_zero (Puiseux.q_ne _) (Puiseux.q_ne _)

/-- The face coordinates and the time on the original plane. -/
def plane (v : (I × I) × I) : D.Pt × ℂ :=
  ((B.u v.1).1,
    turnTime (stripTime a.ray.z b.ray.z) (fun v => (B.u v).2) v)

/-- The logarithm of the plane time on this very strip. -/
def log : (I × I) × I → ℂ :=
  turnLog (stripLog a.ray.z b.ray.z) (fun v => (B.u v).2)

theorem plane_zero (i r : I) : B.plane ((i, 0), r) = (p i, 0) := by
  simp [plane, B.bottom, turnTime, stripTime]

theorem plane_one (v : I × I) : B.plane (v, 1) = B.plane (v, 0) := by
  simp [plane, turnTime, show Puiseux.q 0 = 1 by simp [Puiseux.q]]

theorem log_one (v : I × I) : B.log (v, 1) = B.log (v, 0) + 1 :=
  turnLog_one _ _ _

theorem plane_cont (v : (I × I) × I) (h : v.1.2 < B.ε) :
    ContinuousAt B.plane v :=
  (B.u.continuous.fst.comp continuous_fst).continuousAt.prodMk_nhds
    (continuousAt_turnTime B.cont.continuousAt B.u.continuous.snd.continuousAt
      (C.unit _ (B.inside_zero v.1 h)) v.2)

theorem log_spec (v : (I × I) × I) (h : v.1.2 ∈ Ioo 0 B.ε) :
    ContinuousAt B.log v ∧ Puiseux.q (B.log v) = (B.plane v).2 :=
  turnLog_strip a b h.1 B.u.continuous.snd.continuousAt
    (C.unit _ (B.inside_zero v.1 h.2)) (C.slit _ (B.inside_zero v.1 h.2)) v.2

end Band

end SectionConjecture.LogBound.PlaneAnchor.Transport
