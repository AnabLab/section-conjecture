import SectionConjecture.Phase2.Patching.SupCompletion

/-!
# The affinoid algebra of a disjoint union of circles

In the gluing step of §3 (`prop:patching`) of *The p-adic section conjecture* (6 October 2026), the
overlap `{|h| = 1}` is a disjoint union of circles, one for each branch disk. Its affinoid algebra
is the product of the algebras of the circles: the characteristic functions of the circles are
uniform limits of rational functions.
-/

namespace SectionConjecture.Phase2

open Standard
open scoped Topology

variable {R : Type} [CommRing R]

/-- A bound for an iterated power that approximates a characteristic function. -/
theorem seminorm_one_sub_pow_le (φ : MulRingSeminorm R) (hφ : IsNonarchimedean φ) {w : R}
    (hw : φ w ≤ 1) (j : ℕ) : φ (1 - (1 - w) ^ j) ≤ φ w := by
  have h1 : φ (1 - w) ≤ 1 := by
    have := hφ 1 (-w)
    rw [← sub_eq_add_neg, map_neg_eq_map, map_one] at this
    exact this.trans (max_le le_rfl hw)
  induction j with
  | zero => simp
  | succ j ih =>
    have : 1 - (1 - w) ^ (j + 1) = (1 - (1 - w) ^ j) + (1 - w) ^ j * w := by ring
    rw [this]
    refine (hφ _ _).trans (max_le ih ?_)
    rw [map_mul, map_pow]
    exact mul_le_of_le_one_left (apply_nonneg φ w) (pow_le_one₀ (apply_nonneg _ _) h1)

variable {β : Type} [Fintype β] {A : β → Type} [∀ Q, NormedCommRing (A Q)]

/-- If a set of points is a disjoint union of finitely many pieces that are separated by
functions `z Q`, the completion for the union is the product of the completions for the pieces. -/
theorem isSupCompletion_pi {Φ : Set (MulRingSeminorm R)} {Ψ : β → Set (MulRingSeminorm R)}
    (hΦ : Φ = ⋃ Q, Ψ Q) (hna : ∀ φ ∈ Φ, IsNonarchimedean φ) {f : ∀ Q, R →+* A Q}
    (hf : ∀ Q, IsSupCompletion (Ψ Q) (f Q)) (z : β → R) {θ : ℝ} (hθ : θ < 1)
    (hz : ∀ Q, ∀ φ ∈ Ψ Q, φ (z Q - 1) ≤ θ) (hz' : ∀ Q Q', Q' ≠ Q → ∀ φ ∈ Ψ Q, φ (z Q') ≤ θ) :
    IsSupCompletion Φ (RingHom.pi f) := by
  classical
  wlog hθ0 : 0 ≤ θ generalizing θ
  · refine this (θ := max θ 0) (max_lt hθ one_pos)
      (fun Q φ hφ ↦ (hz Q φ hφ).trans (le_max_left _ _))
      (fun Q Q' h φ hφ ↦ (hz' Q Q' h φ hφ).trans (le_max_left _ _)) (le_max_right _ _)
  have hmem {Q : β} {φ : MulRingSeminorm R} (hφ : φ ∈ Ψ Q) : φ ∈ Φ := by
    rw [hΦ]
    exact Set.mem_iUnion_of_mem Q hφ
  constructor
  · -- The approximate characteristic functions.
    let ε (j : ℕ) (Q : β) : R := 1 - (1 - z Q ^ j) ^ j
    have hε (j : ℕ) {Q Q' : β} {φ : MulRingSeminorm R} (hφ : φ ∈ Ψ Q) :
        φ (ε j Q' - if Q' = Q then 1 else 0) ≤ θ ^ j := by
      have hn := hna φ (hmem hφ)
      split_ifs with h
      · subst h
        have h1 : φ (1 - z Q') ≤ θ := by rw [map_sub_rev]; exact hz Q' φ hφ
        have h2 := (seminorm_one_sub_pow_le φ hn (h1.trans hθ.le) j).trans h1
        rw [sub_sub_cancel] at h2
        rw [show ε j Q' - 1 = -((1 - z Q' ^ j) ^ j) by simp only [ε]; ring, map_neg_eq_map, map_pow]
        exact pow_le_pow_left₀ (apply_nonneg _ _) h2 j
      · have h1 : φ (z Q' ^ j) ≤ θ ^ j := by
          rw [map_pow]
          exact pow_le_pow_left₀ (apply_nonneg _ _) (hz' Q Q' h φ hφ) j
        rw [sub_zero]
        exact (seminorm_one_sub_pow_le φ hn (h1.trans (pow_le_one₀ hθ0 hθ.le)) j).trans h1
    intro a
    refine Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_
    choose r hr using fun Q ↦ (hf Q).denseRange.exists_dist_lt (a Q) (half_pos hδ)
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ Q Q', ‖f Q (r Q')‖ ≤ B := by
      refine ⟨∑ Q, ∑ Q', ‖f Q (r Q')‖, fun Q Q' ↦ ?_⟩
      refine (Finset.single_le_sum (f := fun Q' ↦ ‖f Q (r Q')‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ Q')).trans ?_
      exact Finset.single_le_sum (f := fun Q ↦ ∑ Q', ‖f Q (r Q')‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ Q)
    have hlim : Filter.Tendsto (fun j : ℕ ↦ (Fintype.card β) * (θ ^ j * B)) Filter.atTop
        (𝓝 ((Fintype.card β) * (0 * B))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ).mul_const _).const_mul _
    rw [zero_mul, mul_zero] at hlim
    obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds (half_pos hδ))).exists
    refine ⟨_, ⟨∑ Q', ε j Q' * r Q', rfl⟩, ?_⟩
    rw [dist_pi_lt_iff hδ]
    intro Q
    have h1 : ‖f Q (∑ Q', ε j Q' * r Q' - r Q)‖ ≤ (Fintype.card β) * (θ ^ j * B) := by
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB Q Q)
      refine (hf Q).norm_le (by positivity) fun φ hφ ↦ ?_
      have h2 : ∑ Q', ε j Q' * r Q' - r Q =
          ∑ Q', (ε j Q' - if Q' = Q then 1 else 0) * r Q' := by
        simp [sub_mul, Finset.sum_sub_distrib]
      rw [h2]
      refine (Finset.le_sum_of_subadditive φ (map_zero φ).le (map_add_le_add φ) _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (θ ^ j * B) fun Q' _ ↦ ?_).trans_eq (by simp)
      rw [map_mul]
      exact mul_le_mul (hε j hφ) (((hf Q).le_norm hφ _).trans (hB Q Q')) (apply_nonneg _ _)
        (by positivity)
    have h3 : dist (a Q) (f Q (∑ Q', ε j Q' * r Q')) ≤
        dist (a Q) (f Q (r Q)) + dist (f Q (r Q)) (f Q (∑ Q', ε j Q' * r Q')) :=
      dist_triangle _ _ _
    rw [dist_comm (f Q (r Q)), dist_eq_norm (f Q (∑ Q', ε j Q' * r Q')), ← map_sub] at h3
    change dist (a Q) (f Q (∑ Q', ε j Q' * r Q')) < δ
    linarith [hr Q]
  · intro x
    constructor
    · rintro _ (rfl | ⟨φ, hφ, rfl⟩)
      · exact norm_nonneg _
      · rw [hΦ] at hφ
        obtain ⟨Q, hQ⟩ := Set.mem_iUnion.mp hφ
        exact ((hf Q).le_norm hQ x).trans (norm_le_pi_norm (RingHom.pi f x) Q)
    · intro c hc
      refine (pi_norm_le_iff_of_nonneg (hc (Set.mem_insert _ _))).mpr fun Q ↦ ?_
      exact (hf Q).norm_le (hc (Set.mem_insert _ _)) fun φ hφ ↦
        hc (Set.mem_insert_of_mem _ ⟨φ, hmem hφ, rfl⟩)

end SectionConjecture.Phase2
