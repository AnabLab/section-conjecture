import SectionConjecture.LogBound.TraceCharts.ReceiverPointPath
import SectionConjecture.LogBound.TraceCharts.ReadPair

/-!
# The arc endpoint before independent perturbations

On a translated cover, evaluate the inverse on the actual designated
coordinates of the small base leg. Every function pulled from its
principal open has the prescribed terminal value.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver Pullback MovingGates Specialize
open SAV AV Vertical.Family InverseChart
open scoped Classical

attribute [local instance] PairPatch.ring PairPatch.alg

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] [Algebra k ℂ]
    {G : AbVar k} {O W : OriginChart G} {σ : Type} [Finite σ] {u : σ → O.R}
    (ν : Parameters O.origin u) (hu : Algebra.adjoin k (Set.range u) = ⊤)
    {d : O.R} (B : PairPatch O d (u ∘ ν.index) ν.coord)
    (π : W.R →ₐ[k] B.A) (hπ : G.map π (chartPoint W) = G.map B.right (chartPoint O))
    (H : B.RightData) (E : Type) [CommRing E] [Algebra (Localization.Away d) E]

local notation "R₀" => Localization.Away d
local notation "R₁" => Cover B.plus.toRingHom E
local notation "inc" => algebraMap B.A R₁

set_option maxHeartbeats 400000 in
include hπ in
/-- The time-only argument in the receiver estimate is an actual torus
endpoint. The bound on the base leg is fixed before the choice of lift. -/
theorem receiver_series_at {I : Type} [Finite I] (params : I → W.R)
    (etale : (algebraMap k W.R).FormalChart params)
    (args : ∀ j, ∃ i, H.args (.inr i) = π (params j))
    {q : R₁ →+* qbar} (τ : qbar →+* ℂ) (x : B.A →ₐ[k] ℂ)
    (hx : (τ.comp q).comp inc = x.toRingHom)
    (L : unitInterval → R₀ →ₐ[k] ℂ) (hL : ∀ a, Continuous fun v => L v a)
    (left : x.comp B.left = (L 0).comp (IsScalarTower.toAlgHom k O.R R₀))
    (right : x.comp π = W.atZero ℂ)
    (near : ∀ v i, ‖L v (algebraMap O.R R₀ (u i)) -
      algebraMap k ℂ (O.origin (u i))‖ < (ν.uniform_eq hu ℂ).choose)
    (target : ν.J → ℂ)
    (last : ∀ i, L 1 (algebraMap O.R R₀ (u (ν.index i))) =
      L 0 (algebraMap O.R R₀ (u (ν.index i))) + target i) :
    letI := coordinates (k := k) B.plus.toRingHom E H.args
    ∀ (l : Receiver.Lift k q (some : ν.J ⊕ ν.J → Option (ν.J ⊕ ν.J)))
      {T : Type} {entry : T → R₁} (D : Receiver.Control l.map entry) {K : ℝ},
      D.slope (Emb.ofCompleted none τ) ≤ K →
      (∀ v i, ‖L v (algebraMap O.R R₀ (u (ν.index i))) -
        L 0 (algebraMap O.R R₀ (u (ν.index i)))‖ < Real.exp (-(K + 1))) →
      ∀ a : R₀, eval τ (Sum.elim target 0)
        (l.series (fromCover B.plus.toRingHom E (algebraMap R₀ E a))) = L 1 a := by
  let := coordinates (k := k) B.plus.toRingHom E H.args
  intro l T entry D K hK small
  let z (v : unitInterval) : ν.J ⊕ ν.J → ℂ :=
    Sum.elim (fun i => L v (algebraMap O.R R₀ (u (ν.index i))) -
      L 0 (algebraMap O.R R₀ (u (ν.index i)))) 0
  have hz : Continuous z := by
    apply continuous_pi
    rintro (i | i)
    · exact (hL _).sub continuous_const
    · exact continuous_const
  have zero : z 0 = 0 := by
    funext i
    cases i <;> simp [z]
  have endpt : z 1 = Sum.elim target 0 := by
    funext i
    cases i <;> simp [z, last]
  have room (v i) : ‖z v i‖ < Real.exp (-(K + 1)) := by
    cases i with
    | inl i => exact small v i
    | inr i =>
      change ‖(0 : ℂ)‖ < _
      rw [norm_zero]
      exact Real.exp_pos _
  obtain ⟨χ, cont, start, base, slots, read⟩ := receiver_series_path l D τ hK z hz zero room
  let b (v : unitInterval) : B.A →ₐ[k] ℂ :=
    ⟨(χ v).comp inc, fun a => by
      have e : algebraMap (MvPolynomial (ν.J ⊕ ν.J) k) R₁ (MvPolynomial.C a) =
          inc (algebraMap k B.A a) := by
        change inc (MvPolynomial.aeval H.args (MvPolynomial.C a)) = _
        rw [MvPolynomial.aeval_C]
      have h := base v a
      change χ v _ = τ (q (algebraMap _ _ (MvPolynomial.C a))) at h
      rw [e] at h
      exact h.trans ((RingHom.congr_fun hx _).trans (x.commutes a))⟩
  have hb : b 0 = x := by
    apply AlgHom.ext
    intro a
    change χ 0 (inc a) = x a
    rw [start]
    exact RingHom.congr_fun hx a
  have values (v i) : b v (H.args i) = x (H.args i) + z v i := by
    have hi : coord k R₁ i = inc (H.args i) := by
      change inc (MvPolynomial.aeval H.args (MvPolynomial.X i)) = _
      rw [MvPolynomial.aeval_X]
    have h := slots v i
    rw [hi] at h
    exact h.trans (congrArg (· + z v i) (RingHom.congr_fun hx _))
  have eq := receiver_pair_path ν hu B π hπ params etale b (fun a => cont (inc a)) L hL
    (by rw [hb, left]) (by rw [hb, right]) near (by
      intro v i
      refine (values v (.inl i)).trans ?_
      change x (B.left (u (ν.index i))) +
        (L v (algebraMap O.R R₀ (u (ν.index i))) - L 0 (algebraMap O.R R₀ (u (ν.index i)))) = _
      have h : x (B.left (u (ν.index i))) = L 0 (algebraMap O.R R₀ (u (ν.index i))) :=
        DFunLike.congr_fun left (u (ν.index i))
      rw [h]
      abel) (by
      intro v j
      obtain ⟨i, hi⟩ := args j
      rw [← hi, hb, values]
      exact add_zero _)
  intro a
  have transfer : inc (B.plus a) = fromCover B.plus.toRingHom E (algebraMap R₀ E a) := by
    let := B.plus.toRingHom.toAlgebra
    exact Algebra.TensorProduct.algebraMap_apply' (A := B.A) (B := E) a
  rw [← endpt, ← read, ← transfer]
  exact RingHom.congr_fun (eq 1) a

end SectionConjecture.LogBound.TraceCharts
