import SectionConjecture.LogBound.PlaneAnchor.BandCoordinates

/-!
# The punctured lift and its ambient coordinates at angle zero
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

namespace Band

/-- The lifted strip reads the prescribed polynomial values through
a full rotation at each positive height. -/
theorem lift (cover : ∀ p : (I × I) × I → J.Pt,
    ContinuousOn p ((univ ×ˢ Ioo 0 B.ε) ×ˢ univ) →
    ∃ m : (I × I) × I → J.Mark, ContinuousOn m ((univ ×ˢ Ioo 0 B.ε) ×ˢ univ) ∧
      ∀ i t r : I, t ∈ Ioo 0 B.ε → J.loc (m ((i, t), r)) = p ((i, t), r)) :
    ∃ m : (I × I) × I → J.Mark, ContinuousOn m ((univ ×ˢ Ioo 0 B.ε) ×ˢ univ) ∧
      (∀ v : I × I, v.2 ∈ Ioo 0 B.ε → J.loc (m (v, 0)) = J.loc (m (v, 1))) ∧
      ∀ v : (I × I) × I, v.1.2 ∈ Ioo 0 B.ε →
        c (J.loc (m v)) = eval (B.plane v).1 (B.plane v).2 := by
  have hc : ContinuousOn (C.puncture ∘ B.plane) ((univ ×ˢ Ioo 0 B.ε) ×ˢ univ) :=
    C.smooth.comp B.continuous_atTurn.continuousOn (fun v hv =>
      ⟨B.inside _ hv.1.2.2 _, B.off v hv.1.2.1⟩)
  obtain ⟨m, hm, loc⟩ := cover _ hc
  refine ⟨m, hm, ?_, ?_⟩
  · rintro ⟨i,t⟩ ht
    rw [loc _ _ _ ht, loc _ _ _ ht, Function.comp_apply, Function.comp_apply, B.plane_one]
  · rintro ⟨⟨i,t⟩,r⟩ ht
    rw [loc _ _ _ ht]
    exact C.reads _ (B.inside _ ht.2 _) (B.off _ ht.1)

/-- Restrict to angle zero to recover the multiplier chart itself. -/
def start (v : I × I) : e.A →+* ℂ :=
  C.ambient (B.u v, stripTime a.ray.z b.ray.z v)

theorem start_coord (v : I × I) (h : v.2 < B.ε) :
    (B.start v).comp g = eval (B.plane (v, 0)).1 (B.plane (v, 0)).2 := by
  rw [start, C.coord _ (B.inside_zero _ h)]
  simp [plane, turnTime, show Puiseux.q 0 = 1 by simp [Puiseux.q]]

theorem start_cont : ContinuousOn B.start {v | v.2 < B.ε} :=
  C.cont.comp (B.u.continuous.prodMk B.cont).continuousOn (fun _ h => B.inside_zero _ h)

theorem start_zero (i : I) : B.start (i, 0) = (p i).toRingHom.comp e.base := by
  simp only [start, B.bottom, stripTime, ite_true]
  exact C.base _

theorem start_ends (j : I) (hj : j < B.ε) :
    B.start (0, j) = a.ray.point j ∧ B.start (1, j) = b.ray.point j := by
  have hl := B.inside_zero (0, j) hj
  have hr := B.inside_zero (1, j) hj
  obtain ⟨ha,hb⟩ := strip_ends a b j
  unfold start
  rw [B.left, ha] at hl ⊢
  rw [B.right, hb] at hr ⊢
  exact ⟨C.on_ray x j hl, C.on_ray y j hr⟩

end Band

end SectionConjecture.LogBound.PlaneAnchor.Transport
