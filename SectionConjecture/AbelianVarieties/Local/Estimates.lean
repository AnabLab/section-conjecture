import SectionConjecture.AbelianVarieties.Local.Pair

/-!
# Estimates for regular functions in a finite system of coordinates

The mixed difference estimate will turn a rational formula for addition
into a quadratic estimate at the identity. No smoothness or analytic
inverse function theorem is required.
-/

open SAV Filter Topology
open scoped TensorProduct

namespace SectionConjecture.AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {R : Type} [CommRing R] [Algebra k R] {G : AbVar k}

/-- The chosen coordinates differ by at most t, including when the
generating list is empty. -/
def Near (s : Finset R) (a x : R →ₐ[k] L) (t : ℝ) : Prop :=
  ∀ r ∈ s, ‖x r - a r‖ ≤ t

variable {a x y : R →ₐ[k] L} {t u : ℝ} {s : Finset R}

theorem Near.refl (s : Finset R) (a : R →ₐ[k] L) (ht : 0 ≤ t) : Near s a a t := by
  intro r _
  rwa [sub_self, norm_zero]

theorem Near.mono (h : Near s a x t) (htu : t ≤ u) : Near s a x u :=
  fun r hr => (h r hr).trans htu

private lemma prod_estimate {A B a b : L} {K H : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hA : ‖A - a‖ ≤ K * t) (hB : ‖B - b‖ ≤ H * t) :
    ‖A * B - a * b‖ ≤ (K * (H + ‖b‖) + ‖a‖ * H) * t := by
  have hb : ‖B‖ ≤ H + ‖b‖ := by
    have hle := hB.trans (mul_le_of_le_one_right hH ht')
    exact (norm_le_norm_sub_add B b).trans (add_le_add_left hle _)
  rw [show A * B - a * b = (A - a) * B + a * (B - b) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc
    _ ≤ K * t * (H + ‖b‖) + ‖a‖ * (H * t) :=
      add_le_add (mul_le_mul hA hb (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
    _ = _ := by ring

/-- Lipschitz estimate with a constant depending on the regular
function, around a fixed point a. -/
theorem regular_bound (a : R →ₐ[k] L) (hs : Algebra.adjoin k (s : Set R) = ⊤) (r : R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x : R →ₐ[k] L, Near s a x t →
      ‖x r - a r‖ ≤ K * t := by
  have hr : r ∈ Algebra.adjoin k (s : Set R) := by simp [hs]
  induction hr using Algebra.adjoin_induction with
  | mem r hr =>
    refine ⟨1, by norm_num, fun t _ _ x hx => ?_⟩
    rw [one_mul]
    exact hx r hr
  | algebraMap r =>
    exact ⟨0, le_rfl, fun _ _ _ _ _ => by simp⟩
  | add r q _ _ ih ih' =>
    obtain ⟨K, hK, hk⟩ := ih
    obtain ⟨H, hH, hh⟩ := ih'
    refine ⟨K + H, by positivity, fun t ht ht' x hx => ?_⟩
    rw [map_add, map_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hk t ht ht' x hx) (hh t ht ht' x hx))
  | mul r q _ _ ih ih' =>
    obtain ⟨K, hK, hk⟩ := ih
    obtain ⟨H, hH, hh⟩ := ih'
    refine ⟨K * (H + ‖a q‖) + ‖a r‖ * H, by positivity, fun t ht ht' x hx => ?_⟩
    rw [map_mul, map_mul]
    exact prod_estimate ht ht' hK hH (hk t ht ht' x hx) (hh t ht ht' x hx)

/-- A linear bound and a quadratic mixed bound for any function on the
product chart. -/
theorem pair_bounds (a : R →ₐ[k] L) (hs : Algebra.adjoin k (s : Set R) = ⊤)
    (r : R ⊗[k] R) :
    ∃ K H : ℝ, 0 ≤ K ∧ 0 ≤ H ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x y : R →ₐ[k] L,
      Near s a x t → Near s a y t →
        ‖pair x y r - pair a a r‖ ≤ K * t ∧
        ‖pair x y r - pair x a r - pair a y r + pair a a r‖ ≤ H * t ^ 2 := by
  induction r using TensorProduct.inductionOn with
  | tmul r q =>
    obtain ⟨K, hK, hk⟩ := regular_bound a hs r
    obtain ⟨H, hH, hh⟩ := regular_bound a hs q
    refine ⟨K * (H + ‖a q‖) + ‖a r‖ * H, K * H, by positivity, by positivity,
      fun t ht ht' x y hx hy => ?_⟩
    simp only [pair_tmul]
    refine ⟨prod_estimate ht ht' hK hH (hk t ht ht' x hx) (hh t ht ht' y hy), ?_⟩
    rw [show x r * y q - x r * a q - a r * y q + a r * a q = (x r - a r) * (y q - a q) by ring,
      norm_mul]
    exact (mul_le_mul (hk t ht ht' x hx) (hh t ht ht' y hy) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  | add r q ih ih' =>
    obtain ⟨K, H, hK, hH, hk⟩ := ih
    obtain ⟨K', H', hK', hH', hk'⟩ := ih'
    refine ⟨K + K', H + H', by positivity, by positivity, fun t ht ht' x y hx hy => ?_⟩
    obtain ⟨l, m⟩ := hk t ht ht' x y hx hy
    obtain ⟨l', m'⟩ := hk' t ht ht' x y hx hy
    simp only [map_add, add_mul]
    constructor
    · rw [add_sub_add_comm]
      exact (norm_add_le _ _).trans (add_le_add l l')
    · rw [add_sub_add_comm, add_sub_add_comm, add_add_add_comm]
      exact (norm_add_le _ _).trans (add_le_add m m')

end
end SectionConjecture.AV.Local
