import SectionConjecture.LogBound.MovingGates.SeriesChart

/-!
# Evaluate the multivariate chart before grouping

Trperiod 800–848. Radial integration and the insertion of the
prime power reproduce exactly the original homogeneous terms.
This identifies the target of interpolation with the ordinary
convergent multivariate expansion.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Ground.Expansion

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds Filter Finset PolyAction
open scoped Topology

variable {J S F : Type} [Field F] {φ : F →+* qbar} [Fintype J]
  {w : S → ℕ} {a : ℕ} {A L : ℝ} (D : Expansion φ w J a A L)
  {K : Type} [NormedField K] [CharZero K]

theorem at_degree (p : Nat.Primes) (c : ℕ) (σ : qbar →+* K) (y : J → K)
    (i : S) (j : ℕ) (hj : 0 < j) :
    σ ((p.val : qbar) ^ ((c + 1) * j) / j) *
      homogeneous (lifted φ (w i) (D.chart.coeff i)) σ y j =
      layer (D.series i) (σ.comp φ) (fun l => (p.val : K) ^ (c + 1) * y l) j := by
  rw [homogeneous, mul_sum, layer]
  refine sum_congr rfl fun s _ => ?_
  rw [lifted, D.numerator_chart, map_mul, map_natCast, map_mul, map_natCast, map_div₀,
    map_pow, map_natCast, map_natCast, RingHom.comp_apply, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin, ← pow_mul]
  have hn : (j : K) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  field_simp

/-- Evaluation as a sum over ordinary monomials. -/
def Evaluates (ψ : F →+* K) (x : J → K) (z : S → K) : Prop :=
  ∀ i, HasSum (fun d => ψ (MvPowerSeries.coeff d (D.series i)) * monoEval d x) (z i)

theorem limit (p : Nat.Primes) (c : ℕ) (σ : qbar →+* K) {y : J → K} {z : S → K}
    (h : D.Evaluates (σ.comp φ) (fun l => (p.val : K) ^ (c + 1) * y l) z) (i : S) :
    Tendsto (radialValue (lifted φ (w i) (D.chart.coeff i)) c p σ y) atTop
      (𝓝 (z i - σ (φ (D.chart.center i)))) := by
  refine (layer_limit (D.series i) (σ.comp φ) _ (h i)).congr' ?_
  refine Eventually.of_forall fun n => ?_
  exact sum_congr rfl fun j hj => (D.at_degree p c σ y i j (mem_Icc.mp hj).1).symm

variable {v : Emb qbar} {p : Nat.Primes} {b : ℕ}

/-- Use the full multivariate expansion as the pointwise input to the tape. -/
theorem values (U : Rule φ v p b) (c : ℕ) (y : J → Small φ v U.t b) {z : S → completedAt v.base}
    (h : D.Evaluates (v.cHom.comp φ)
      (fun l => (p.val : completedAt v.base) ^ (c + 1) * (y l).val.val) z) :
    U.Values w c D.chart y z :=
  D.limit p c v.cHom (y := fun l => (y l).val.val) h

end
end SectionConjecture.LogBound.MovingGates.Radial.Ground.Expansion
