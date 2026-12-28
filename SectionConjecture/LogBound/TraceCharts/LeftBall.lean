import SectionConjecture.LogBound.TraceCharts.JointLeft
import SectionConjecture.LogBound.TraceCharts.CompactRadius
import SectionConjecture.LogBound.LocalSplitting.PairOrigins

/-!
# A common ball of ordinary increments

Trperiod 981–1013 and trmean 316–323. The radius must precede
the choice of complex embedding of the algebraic extension. On this
ball each left lift stays in the prescribed period neighbourhood.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open SAV AV Filter Topology Metric AlgebraicGeometry CategoryTheory
open Vertical Trace TraceRows InverseChart Counterexample.Coordinates Projection.Geometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {P : Projector G p} [Algebra P.F ℂ]
  (D : Perturbation P) (T : OriginChart (target P)) {σ : Type} {u : σ → T.R}
  (ν : Parameters T.origin u)

local instance : Algebra P.F k := P.incl.toAlgebra
local notation "Y" => Sol (algebraMap P.F ℂ) k

/-- A holomorphic left inverse in the selected slots on an open ball,
with period representative bounded by ε. -/
def HasLeftBall [Algebra k ℂ] (hincl : (algebraMap k ℂ).comp P.incl = algebraMap P.F ℂ)
    (ε r : ℝ) : Prop :=
  ∃ (L : (ν.J → ℂ) → T.R →ₐ[k] ℂ) (l : (ν.J → ℂ) → Space P.a),
    L 0 = T.atZero ℂ ∧ l 0 = 0 ∧ ∀ z ∈ ball (0 : ν.J → ℂ) r,
      ((∀ j, L z (u (ν.index j)) = algebraMap k ℂ (T.origin (u (ν.index j))) + z j) ∧
      (∀ a, AnalyticAt ℂ (fun w => L w a) z) ∧ AnalyticAt ℂ l z ∧
      pointAt hincl (targetCart P) D.q.lie (l z) = T.point (L z)) ∧ l z ∈ ball 0 ε

/-- Around each embedding, use one inverse for all nearby embeddings
and then view its values as algebra maps. -/
private theorem nearby_ball {ε : ℝ} (hε : 0 < ε) (θ₀ : Y) :
    ∃ r > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ [Algebra k ℂ], algebraMap k ℂ = θ.toRingHom →
      ∀ hincl, HasLeftBall D T ν hincl ε r := by
  classical
  obtain ⟨v, l, h₀, ht, h⟩ := joint_left_period D T ν θ₀
  obtain ⟨r, hr, H⟩ := local_ball θ₀ _ (h.and (ht.eventually (ball_mem_nhds _ hε)))
  refine ⟨r, hr, ?_⟩
  filter_upwards [h₀, H] with θ hθ hnear inst he hincl
  let L (z : ν.J → ℂ) : T.R →ₐ[k] ℂ :=
    if e : ∀ c, v θ z (algebraMap k T.R c) = algebraMap k ℂ c then
      { toRingHom := v θ z, commutes' := e }
    else T.atZero ℂ
  have hv (z) (hz : z ∈ ball (0 : ν.J → ℂ) r) : (L z).toRingHom = v θ z := by
    have e (c) : v θ z (algebraMap k T.R c) = algebraMap k ℂ c :=
      RingHom.congr_fun ((hnear z hz).1.1.trans he.symm) c
    unfold L
    rw [dite_eq_left e]
  refine ⟨L, l θ, ?_, hθ.2, ?_⟩
  · have hx := (hv _ (mem_ball_self hr)).trans hθ.1
    exact AlgHom.ext (RingHom.congr_fun (hx.trans (congrArg (·.comp T.origin.toRingHom) he.symm)))
  · intro z hz
    obtain ⟨⟨_, hs, ha, hl, hp⟩, hb⟩ := hnear z hz
    refine ⟨⟨?_, ?_, hl, ?_⟩, hb⟩
    · intro j
      change (L z).toRingHom _ = _
      rw [hv z hz, he]
      exact hs j
    · intro a
      apply (ha a).congr
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact RingHom.congr_fun (hv w hw).symm a
    · symm
      apply (projection_value (targetCart P) T hincl (L z) _).mp
      rw [hv z hz]
      exact hp

/-- The one radius works at every extension of the ground embedding,
including when the field of definition is infinite over the ground. -/
theorem uniform_left_ball [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ [Algebra k ℂ] (hincl : (algebraMap k ℂ).comp P.incl = algebraMap P.F ℂ),
      HasLeftBall D T ν hincl ε r := by
  have : IsScalarTower ℚ P.F k := .of_algebraMap_eq' (RingHom.ext_rat _ _)
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := k) P.F
  have hc := LocalSplitting.Receiver.Pullback.compact_embeddings (algebraMap P.F ℂ) k
  let Q (θ : Y) (r : ℝ) := ∀ [Algebra k ℂ], algebraMap k ℂ = θ.toRingHom →
    ∀ hincl, HasLeftBall D T ν hincl ε r
  have mono : ∀ θ r s, 0 < s → s ≤ r → Q θ r → Q θ s := by
    intro θ r s _ hs h inst he hincl
    obtain ⟨L, l, hL, hl, hh⟩ := h he hincl
    exact ⟨L, l, hL, hl, fun z hz => hh z (ball_subset_ball hs hz)⟩
  obtain ⟨r, hr, hh⟩ := common_radius hc Q mono (nearby_ball D T ν hε)
  refine ⟨r, hr, ?_⟩
  intro inst hincl
  exact hh ⟨algebraMap k ℂ, RingHom.congr_fun hincl⟩ rfl hincl

end SectionConjecture.LogBound.TraceCharts
