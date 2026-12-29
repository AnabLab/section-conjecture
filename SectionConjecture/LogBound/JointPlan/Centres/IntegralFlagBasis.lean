import SectionConjecture.LogBound.JointPlan.Centres.AdaptedCuts
import OAI.Combinatorics.Progressions.Estimates.SaturatedFlag

/-!
# Integral bases adapted to a finite filtration

For #2721, #3672 doubt 5. The indices are the finitely many possible
weights of an ambient basis, with repetitions allowed.

This is the adapted basis that "Two integral lifting steps" in `blueprint/Proof-RankTable.md`
uses twice: once for the weight-adapted basis of the kernel `U'`, and once for the basis of `C`
adapted to the saturated cuts, whose vectors are lifted at their first cut. The proof applies
`exists_basis_with_nested_supports_of_monotone_saturated_flag` from openai/math to the steps of
the filtration at the distinct weights in increasing order. Each basis vector gets the weight of
the first step that contains it.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

/-- A filtration by pure sublattices splits simultaneously over the integers.
The filtration may omit some of the indicated jumps. -/
theorem exists_integral_flag_basis {M I : Type} [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Finite I]
    (μ : I → ℝ) (F : ℝ → Submodule ℤ M)
    (pure_cut : ∀ t, Module.IsTorsionFree ℤ (M ⧸ F t))
    (top : ∀ t, (∀ i, μ i ≤ t) → F t = ⊤)
    (bot : ∀ t, (∀ i, t < μ i) → F t = ⊥)
    (cuts : ∀ t u, (∀ i, μ i ≤ t → μ i ≤ u) → F t ≤ F u) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℤ M)) ℤ M)
      (w : Fin (Module.finrank ℤ M) → ℝ),
      (∀ i, w i ∈ Set.range μ) ∧
      ∀ t x, x ∈ F t ↔ ∀ i, t < w i → b.repr x i = 0 := by
  classical
  -- All `ℤ`-module structures agree; use the one that openai/math uses.
  obtain rfl : ‹Module ℤ M› = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  open OAI.Erdos3.IntegerBasisReduction.SaturatedFlag in
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · -- Without weights the module vanishes.
    have h : (⊤ : Submodule ℤ M) = ⊥ :=
      (top 0 fun i => isEmptyElim i).symm.trans (bot 0 fun i => isEmptyElim i)
    have h0 (x : M) : x = 0 := by
      have hx : x ∈ (⊥ : Submodule ℤ M) := h ▸ Submodule.mem_top
      exact (Submodule.mem_bot ℤ).mp hx
    have hr : Module.finrank ℤ M = 0 := by
      have : Subsingleton M := ⟨fun x y => (h0 x).trans (h0 y).symm⟩
      exact Module.finrank_zero_of_subsingleton
    refine ⟨Module.finBasis ℤ M, fun i => absurd i.2 (by omega), fun i => absurd i.2 (by omega),
      fun t x => ?_⟩
    rw [h0 x]
    simp
  · have := Fintype.ofFinite I
    -- The distinct weights in increasing order.
    let V : Finset ℝ := Finset.univ.image μ
    let v : Fin V.card ↪o ℝ := V.orderEmbOfFin rfl
    have hvV (j : Fin V.card) : ∃ i, μ i = v j := by
      have h : v j ∈ Finset.univ.image μ := V.orderEmbOfFin_mem rfl j
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
      exact ⟨i, hi⟩
    have hrange : Set.range v = (V : Set ℝ) := V.range_orderEmbOfFin rfl
    have hμv (i : I) : ∃ j, v j = μ i := by
      have h : μ i ∈ Set.range v := by
        rw [hrange]
        simp [V]
      exact h
    have hk : 0 < V.card := Finset.card_pos.mpr ⟨μ i₀, by simp [V]⟩
    let last : Fin V.card := ⟨V.card - 1, by omega⟩
    -- The steps at these weights form a monotone chain of saturated sublattices.
    have hsat (t : ℝ) : IsSaturated (F t) := fun a x ha hx => by
      have := pure_cut t
      rw [← Submodule.Quotient.mk_eq_zero (F t), Submodule.Quotient.mk_smul] at hx
      exact (Submodule.Quotient.mk_eq_zero (F t)).mp ((smul_eq_zero_iff_right ha).mp hx)
    let P : Fin V.card → Submodule ℤ M := fun j => F (v j)
    have hP : Monotone P := fun j j' hjj' => cuts _ _ fun i hi => hi.trans (v.monotone hjj')
    obtain ⟨κ, _, b, s, hs, hPs⟩ :=
      exists_basis_with_nested_supports_of_monotone_saturated_flag V.card
        (Module.finBasis ℤ M) P (fun j => hsat _) hP
    -- Every basis vector lies in the last step, which is everything.
    have hlast (c : κ) : c ∈ s last := by
      have htop : P last = ⊤ := top _ fun i => by
        obtain ⟨j, hj⟩ := hμv i
        rw [← hj]
        exact v.monotone (Fin.le_iff_val_le_val.mpr
          (show j.val ≤ V.card - 1 by have := j.isLt; omega))
      have hc : b c ∈ Submodule.span ℤ (b '' s last) := by
        rw [← hPs, htop]
        exact Submodule.mem_top
      rw [b.mem_span_image, b.repr_self] at hc
      exact hc (by simp)
    -- The first step containing a basis vector.
    let first (c : κ) : Fin V.card :=
      (Finset.univ.filter fun j => c ∈ s j).min' ⟨last, by simp [hlast c]⟩
    have hfirst (c : κ) (j : Fin V.card) : c ∈ s j ↔ first c ≤ j := by
      constructor
      · intro h
        exact Finset.min'_le _ _ (by simp [h])
      · intro h
        have hm := Finset.min'_mem (Finset.univ.filter fun j => c ∈ s j)
          ⟨last, by simp [hlast c]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hs h hm
    have key (t : ℝ) (x : M) : x ∈ F t ↔ ∀ c, t < v (first c) → b.repr x c = 0 := by
      by_cases hex : ∃ j, v j ≤ t
      · have hne : (Finset.univ.filter fun j => v j ≤ t).Nonempty := by
          obtain ⟨j, hj⟩ := hex
          exact ⟨j, by simp [hj]⟩
        -- The last step at or below `t`.
        let jt := (Finset.univ.filter fun j => v j ≤ t).max' hne
        have hjt : v jt ≤ t := by
          have hm := Finset.max'_mem _ hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact hm
        have hmax (j : Fin V.card) (hj : v j ≤ t) : j ≤ jt :=
          Finset.le_max' _ _ (by simp [hj])
        have hF : F t = P jt := by
          refine le_antisymm (cuts _ _ fun i hi => ?_) (cuts _ _ fun i hi => hi.trans hjt)
          obtain ⟨j, hj⟩ := hμv i
          rw [← hj] at hi ⊢
          exact v.monotone (hmax j hi)
        rw [hF, hPs, b.mem_span_image]
        constructor
        · intro h c hc
          by_contra hne'
          have hcs : c ∈ s jt := h (Finsupp.mem_support_iff.mpr hne')
          rw [hfirst] at hcs
          exact absurd hc (not_lt.mpr ((v.monotone hcs).trans hjt))
        · intro h c hc
          rw [Finset.mem_coe, Finsupp.mem_support_iff] at hc
          by_contra hcs
          rw [hfirst, not_le] at hcs
          refine hc (h c ?_)
          by_contra hle
          exact absurd (hmax _ (not_lt.mp hle)) (not_le.mpr hcs)
      · simp only [not_exists, not_le] at hex
        have hF : F t = ⊥ := bot t fun i => by
          obtain ⟨j, hj⟩ := hμv i
          rw [← hj]
          exact hex j
        rw [hF, Submodule.mem_bot]
        constructor
        · rintro rfl c _
          simp
        · intro h
          exact b.repr.map_eq_zero_iff.mp (Finsupp.ext fun c => h c (hex _))
    -- Index the basis by the rank.
    let e : κ ≃ Fin (Module.finrank ℤ M) :=
      Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
    refine ⟨b.reindex e, fun i => v (first (e.symm i)), fun i => ?_, fun t x => ?_⟩
    · obtain ⟨i', hi'⟩ := hvV (first (e.symm i))
      exact ⟨i', hi'⟩
    · rw [key t x]
      simp only [Module.Basis.repr_reindex_apply]
      constructor
      · intro h i
        exact h _
      · intro h c
        simpa using h (e c)

end SectionConjecture.LogBound.JointPlan.Centres
