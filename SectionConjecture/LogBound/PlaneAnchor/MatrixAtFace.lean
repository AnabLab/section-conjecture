import SectionConjecture.LogBound.PlaneAnchor.AlgebraicFace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Polynomial Matrix Filter Topology

/-- If `X ^ m * q` agrees near zero, away from zero, with `w ^ (m + j)` times a function
that is continuous at zero, then `q` at zero is `0 ^ j` times the value of that function. -/
private theorem eval_zero_of_eventually {q : ℂ[X]} {m j : ℕ} {g : ℂ → ℂ}
    (hg : ContinuousAt g 0)
    (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), (X ^ m * q).eval w = w ^ (m + j) * g w) :
    q.eval 0 = 0 ^ j * g 0 := by
  have h' : ∀ᶠ w in 𝓝[≠] (0 : ℂ), q.eval w = w ^ j * g w := by
    filter_upwards [h, self_mem_nhdsWithin] with w hw hw0
    rw [eval_mul, eval_pow, eval_X, pow_add, mul_assoc] at hw
    exact mul_left_cancel₀ (pow_ne_zero _ hw0) hw
  exact tendsto_nhds_unique
    (((q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).congr' h')
    ((((continuous_pow j).continuousAt.mul hg).tendsto).mono_left nhdsWithin_le_nhds)

/-- A polynomial that agrees near zero, away from zero, with `w ^ k` times a function
continuous at zero has that function's value at zero as its `k`-th coefficient. -/
theorem coeff_eq_of_eventually_eval {p : ℂ[X]} {k : ℕ} {g : ℂ → ℂ}
    (hg : ContinuousAt g 0) (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), p.eval w = w ^ k * g w) :
    p.coeff k = g 0 := by
  have hdvd : ∀ m ≤ k, X ^ m ∣ p := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      obtain ⟨q, rfl⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨j, rfl⟩ : ∃ j, k = m + (j + 1) := ⟨k - m - 1, by omega⟩
      have hq := eval_zero_of_eventually hg h
      rw [pow_succ, mul_zero, zero_mul, ← coeff_zero_eq_eval_zero, ← X_dvd_iff] at hq
      rw [pow_succ]
      exact mul_dvd_mul_left _ hq
  obtain ⟨q, rfl⟩ := hdvd k le_rfl
  have hq := eval_zero_of_eventually (j := 0) hg (by rwa [add_zero])
  rw [pow_zero, one_mul, ← coeff_zero_eq_eval_zero] at hq
  rw [coeff_X_pow_mul']
  simp [hq]

/-- Descend an analytic limit of a matrix over the punctured polynomial
chart to a matrix over the base. The pole orders and the open denominators
may depend on the entry. The punctured identity is only a germ at each
complex point. -/
theorem matrix_at_face {A S n : Type} [CommRing A]
    (σ : S → A →+* ℂ) (sep : ∀ a : A, (∀ s, σ s a = 0) → a = 0)
    (G T : S → ℂ → Matrix n n ℂ)
    (regular : ∀ s i j, ContinuousAt (fun w => T s w i j) 0)
    (same : ∀ s, ∀ᶠ w in 𝓝[≠] (0 : ℂ), T s w = G s w)
    (rat : ∀ i j, ∃ (P H : A[X]) (k : ℕ), IsUnit (H.coeff 0) ∧
      ∀ s, ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        (P.map (σ s)).eval w = w ^ k * (H.map (σ s)).eval w * G s w i j) :
    ∃ R : Matrix n n A, ∀ s, R.map (σ s) = T s 0 := by
  -- Each entry is the leading coefficient divided by the constant term of its denominator.
  have _ := sep
  choose P H k hu hPH using rat
  refine ⟨Matrix.of fun i j => (P i j).coeff (k i j) * ↑(hu i j).unit⁻¹, fun s => ?_⟩
  ext i j
  have hg : ContinuousAt (fun w => ((H i j).map (σ s)).eval w * T s w i j) 0 :=
    ((H i j).map (σ s)).continuous.continuousAt.mul (regular s i j)
  have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ((P i j).map (σ s)).eval w =
      w ^ k i j * (((H i j).map (σ s)).eval w * T s w i j) := by
    filter_upwards [hPH i j s, same s] with w h₁ h₂
    rw [h₁, h₂, mul_assoc]
  have key := coeff_eq_of_eventually_eval hg hev
  simp only [coeff_map, ← coeff_zero_eq_eval_zero] at key
  simp only [Matrix.map_apply, Matrix.of_apply]
  rw [map_mul, key, mul_comm (σ s _) (T s 0 i j), mul_assoc, ← map_mul,
    IsUnit.mul_val_inv, map_one, mul_one]

end SectionConjecture.LogBound.PlaneAnchor
