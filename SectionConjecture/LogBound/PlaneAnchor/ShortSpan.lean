import SectionConjecture.LogBound.PlaneAnchor.ShortLifts
import SectionConjecture.LogBound.PlaneAnchor.PlaneModerate

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open OAI.NumberTheory.Transcendence.Betti

/-- All short closed words occur among the rows. Extra rows, including
zeros for words that do not close, do not affect the conclusion. -/
theorem short_span {B E A n I : Type} [TopologicalSpace B] [TopologicalSpace E]
    [PathConnectedSpace B] [Fintype n] [DecidableEq n] [Fintype I]
    {p : E → B} (hp : IsCoveringMap p)
    (b : B) {d : ℕ} (s : Fin d ≃ {x : E // p x = b})
    (γ : A → Path b b) (rev : A → A) (hr : ∀ i, γ (rev i) = (γ i).symm)
    (gen : Subgroup.closure (Set.range (fun i => FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ i)))) = ⊤)
    (c : n → cohom ℂ E 1) (hc : LinearIndependent ℂ c) (M : Matrix I n ℂ)
    (rows : ∀ (i : Fin d) (w : List A), w.length ≤ 2 * d - 1 →
      ∀ q : Path (s i).val (s i).val, (∀ t, p (q t) = routeWord γ w t) →
        ∃ j, ∀ k, M j k = loopValue q (c k)) :
    ∃ L : Matrix n I ℂ, L * M = 1 := by
  classical
  -- a kernel vector gives a class that vanishes on every short closed lift
  have hker : LinearMap.ker (Matrix.toLin' M) = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun v hv => ?_
    have hMv (j : I) : ∑ k, M j k * v k = 0 := by
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using congrFun hv j
    have hzero : ∑ k, v k • c k = 0 := by
      refine short_lifts hp b s γ rev hr gen _ fun i w hw q hq => ?_
      obtain ⟨j, hj⟩ := rows i w hw q hq
      rw [map_sum]
      simp only [loopValue_smul, smul_eq_mul, ← hj]
      exact (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans (hMv j)
    exact funext (Fintype.linearIndependent_iff.mp hc v hzero)
  -- split the injective map and read the splitting as a matrix
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' M) hker
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  conv_lhs => rw [← LinearMap.toMatrix'_toLin' M]
  rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]

end SectionConjecture.LogBound.PlaneAnchor.Comb
