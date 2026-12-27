import Mathlib.LinearAlgebra.Matrix.Rank
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-!
# Small solutions of linear systems with rows of bounded height

`lemma:height-kernel` in §5 of *The Abelian Zilber–Pink Conjecture* (24 September 2026,
`05-minimal.tex`, lines 24–48): the space of solutions of a linear system whose rows have height at
most `T` has a spanning family of height `O(T)`, indexed by the unknowns and possibly containing
zero vectors, with no condition on the number of rows or on their fields of definition
(`exists_small_basis`). The family is normalized by free coordinates, so it is fixed by
every automorphism which preserves the space of solutions. The heights of its vectors are bounded
by expressing them by minors (`projectiveHeight_le_of_kernel`).
-/

open Module OAI.NumberTheory.Transcendence Arith

namespace SectionConjecture.Phase2.MinimalProducts

variable {k : Type} [Field k]

/-- The signed maximal minors of a matrix with one more column than rows. -/
noncomputable def minors {m : ℕ} (a : Fin m → Fin (m + 1) → k) (j : Fin (m + 1)) : k :=
  (-1) ^ (j : ℕ) * (Matrix.of fun i l => a i (j.succAbove l)).det

/-- The determinant obtained by adjoining a first row is its scalar product with the signed
maximal minors of the remaining rows. -/
theorem det_cons_eq {m : ℕ} (a : Fin m → Fin (m + 1) → k) (x : Fin (m + 1) → k) :
    (Matrix.of (Fin.cons x a : Fin (m + 1) → Fin (m + 1) → k)).det = ∑ j, x j * minors a j := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [minors, mul_left_comm, ← mul_assoc]
  rfl

/-- The signed maximal minors of a matrix are orthogonal to each row. -/
theorem sum_minors {m : ℕ} (a : Fin m → Fin (m + 1) → k) (i : Fin m) :
    ∑ j, a i j * minors a j = 0 := by
  rw [← det_cons_eq]
  refine Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm ?_
  change (Fin.cons (a i) a : Fin (m + 1) → Fin (m + 1) → k) 0 =
    (Fin.cons (a i) a : Fin (m + 1) → Fin (m + 1) → k) i.succ
  rw [Fin.cons_zero, Fin.cons_succ]

/-- A matrix with linearly independent rows and one more column than rows has a nonzero vector
of signed maximal minors. -/
theorem minors_ne_zero {m : ℕ} {a : Fin m → Fin (m + 1) → k} (ha : LinearIndependent k a) :
    minors a ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ Submodule.span k (Set.range a) := by
    by_contra! h
    have h1 := finrank_span_eq_card ha
    have h2 : Submodule.span k (Set.range a) = ⊤ := eq_top_iff.mpr fun x _ => h x
    rw [h2, finrank_top] at h1
    simp at h1
  have h2 := (linearIndependent_finCons.mpr ⟨ha, hx⟩)
  have h3 : (Matrix.of (Fin.cons x a : Fin (m + 1) → Fin (m + 1) → k)).det ≠ 0 := by
    refine (Matrix.isUnit_iff_isUnit_det _).mp ?_ |>.ne_zero
    exact Matrix.linearIndependent_rows_iff_isUnit.mp h2
  rw [det_cons_eq] at h3
  exact fun h => h3 (by simp [h])

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- For a matrix with `m` rows of projective height at most `T` and a nonzero vector of signed
maximal minors, that vector has projective height at most `log (m!) + m T`. -/
theorem projectiveHeight_minors_le {m : ℕ} (a : Fin m → Fin (m + 1) → k) {T : ℝ}
    (hT : ∀ i, projectiveHeight (a i) ≤ T) (h0 : minors a ≠ 0) :
    projectiveHeight (minors a) ≤ Real.log (m.factorial) + m * T := by
  let f : Emb k → ℝ := fun v => v.arch (Real.log m.factorial) + ∑ i, v.logs (a i)
  have hl (i : Fin m) := Emb.light_logs (K := k) (Set.finite_range (a i))
  have hs : Emb.light fun v : Emb k => ∑ i, v.logs (a i) := Emb.light_sum fun i _ => hl i
  have hf : Emb.light f := (Emb.light_arch _).add hs
  have hmean : Emb.mean k f = Real.log m.factorial + ∑ i, projectiveHeight (a i) := by
    simp only [f]
    rw [Emb.mean_add, Emb.mean_arch, Emb.mean_sum]
    simp only [Emb.mean_logs (Set.finite_range _)]
  refine (Emb.projectiveHeight_le (Set.finite_range _) h0 hf fun v j => ?_).trans ?_
  · have h1 : v.abv ((-1 : k) ^ (j : ℕ)) = 1 := by
      rw [map_pow, v.abv.map_neg, map_one, one_pow]
    rw [minors, map_mul, h1, one_mul, Matrix.det_apply]
    refine v.abv_sum_le_of_card (le_of_eq ?_) fun σ _ => ?_
    · rw [Real.exp_log (by positivity), Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    · have h2 :
          v.abv (Equiv.Perm.sign σ • ∏ i, (Matrix.of fun i l => a i (j.succAbove l)) (σ i) i) =
          v.abv (∏ i, (Matrix.of fun i l => a i (j.succAbove l)) (σ i) i) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [h2, ← Equiv.sum_comp σ]
      exact v.abv_prod_le fun i _ => v.abv_le_exp_logs (Set.finite_range (a (σ i)))
        (j.succAbove i)
  · rw [hmean]
    gcongr
    refine (Finset.sum_le_card_nsmul _ _ T fun i _ => hT i).trans_eq ?_
    simp

/-- A vector which spans the space of solutions of a system has bounded height. -/
theorem projectiveHeight_le_of_kernel {n : ℕ} {R : Set (Fin n → k)} {T : ℝ} (hT0 : 0 ≤ T)
    (hR : ∀ x ∈ R, projectiveHeight x ≤ T) {w : Fin n → k} (hw0 : w ≠ 0)
    (hw : ∀ x ∈ R, ∑ i, x i * w i = 0)
    (hu : ∀ c : Fin n → k, (∀ x ∈ R, ∑ i, x i * c i = 0) → ∃ s : k, c = s • w) :
    projectiveHeight w ≤ Real.log n.factorial + n * T := by
  obtain ⟨b, hbR, hspan, hb⟩ := exists_linearIndependent k R
  have hfin : b.Finite := hb.setFinite
  have := hfin.fintype
  obtain ⟨m, ⟨e⟩⟩ : ∃ m, Nonempty (Fin m ≃ b) := ⟨_, ⟨(Fintype.equivFin b).symm⟩⟩
  let a : Fin m → Fin n → k := fun i => (e i).1
  have ha : LinearIndependent k a := hb.comp e e.injective
  have hak (c : Fin n → k) (hc : ∀ i, ∑ j, a i j * c j = 0) : ∀ x ∈ R, ∑ i, x i * c i = 0 := by
    have h1 : ∀ x ∈ Submodule.span k b, ∑ i, x i * c i = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => simpa [a] using hc (e.symm ⟨x, hx⟩)
      | zero => simp
      | add x y _ _ hx hy => simp [add_mul, Finset.sum_add_distrib, hx, hy]
      | smul s x _ hx => simp [mul_assoc, ← Finset.mul_sum, hx]
    exact fun x hx => h1 x (hspan ▸ Submodule.subset_span hx)
  -- the number of rows
  have hn : n = m + 1 := by
    let M : Matrix (Fin m) (Fin n) k := Matrix.of a
    have h1 : M.rank = m := by
      have := LinearIndependent.rank_matrix (M := M) ha
      simpa using this
    have h2 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have h3 : LinearMap.ker M.mulVecLin = Submodule.span k {w} := by
      ext c
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro hc
        obtain ⟨s, hs⟩ := hu c (hak c fun i => congrFun hc i)
        exact ⟨s, hs.symm⟩
      · rintro ⟨s, rfl⟩
        rw [map_smul]
        have : M.mulVecLin w = 0 := funext fun i => hw _ (hbR (e i).2)
        rw [this, smul_zero]
    rw [h3, finrank_span_singleton hw0] at h2
    change M.rank + 1 = _ at h2
    rw [h1] at h2
    simpa using h2.symm
  subst hn
  have h0 := minors_ne_zero ha
  obtain ⟨s, hs⟩ := hu _ (hak _ (sum_minors a))
  have hs0 : s ≠ 0 := fun h => h0 (by rw [hs, h, zero_smul])
  have h1 := projectiveHeight_minors_le a (fun i => hR _ (hbR (e i).2)) h0
  have h2 : projectiveHeight (minors a) = projectiveHeight w := by
    rw [hs]
    exact projectiveHeight_mul (Set.finite_range w) hs0
  rw [← h2]
  refine h1.trans ?_
  gcongr
  · exact Nat.le_succ m
  · exact Nat.le_succ m

/-- A system with rows of projective height at most `T` has a spanning family of solutions indexed
by `Fin n`, possibly containing zero vectors, with affine heights at most `log (n!) + n T` and fixed
by every field endomorphism preserving the solution space (`lemma:height-kernel`, `05-minimal.tex`,
lines 24–48). -/
theorem exists_small_basis {n : ℕ} (R : Set (Fin n → k)) {T : ℝ} (hT0 : 0 ≤ T)
    (hR : ∀ x ∈ R, projectiveHeight x ≤ T) :
    ∃ w : Fin n → Fin n → k, (∀ b, ∀ x ∈ R, ∑ i, x i * w b i = 0) ∧
      (∀ c : Fin n → k, (∀ x ∈ R, ∑ i, x i * c i = 0) → c ∈ Submodule.span k (Set.range w)) ∧
      (∀ b, affineHeight (w b) ≤ Real.log n.factorial + n * T) ∧
      ∀ τ : k →+* k, (∀ c : Fin n → k, (∀ x ∈ R, ∑ i, x i * c i = 0) →
        ∀ x ∈ R, ∑ i, x i * τ (c i) = 0) → ∀ b i, τ (w b i) = w b i := by
  classical
  let W : Submodule k (Fin n → k) :=
    { carrier := {c | ∀ x ∈ R, ∑ i, x i * c i = 0}
      add_mem' := fun ha hb x hx => by
        simp [mul_add, Finset.sum_add_distrib, ha x hx, hb x hx]
      zero_mem' := fun x _ => by simp
      smul_mem' := fun s c hc x hx => by
        simp [mul_left_comm _ s, ← Finset.mul_sum, hc x hx] }
  -- a minimal set of coordinates which determines the solutions
  obtain ⟨B, hB, hBmin⟩ : ∃ B : Finset (Fin n), (∀ c ∈ W, (∀ b ∈ B, c b = 0) → c = 0) ∧
      ∀ B' ⊂ B, ¬ ∀ c ∈ W, (∀ b ∈ B', c b = 0) → c = 0 := by
    obtain ⟨B, hB, hm⟩ := WellFounded.has_min (wellFounded_lt (α := Finset (Fin n)))
      {B | ∀ c ∈ W, (∀ b ∈ B, c b = 0) → c = 0}
      ⟨Finset.univ, fun c _ h => funext fun b => h b (Finset.mem_univ b)⟩
    exact ⟨B, hB, fun B' h h' => hm B' h' h⟩
  have hex (b : Fin n) (hb : b ∈ B) : ∃ c ∈ W, c b = 1 ∧ ∀ b' ∈ B, b' ≠ b → c b' = 0 := by
    have h1 := hBmin _ (Finset.erase_ssubset hb)
    push Not at h1
    obtain ⟨c, hc, hcB, hc0⟩ := h1
    have hcb : c b ≠ 0 := fun h => hc0 (hB c hc fun b' hb' => by
      by_cases h' : b' = b
      · rwa [h']
      · exact hcB b' (Finset.mem_erase.mpr ⟨h', hb'⟩))
    refine ⟨(c b)⁻¹ • c, W.smul_mem _ hc, by simp [hcb], fun b' hb' h => ?_⟩
    simp [hcB b' (Finset.mem_erase.mpr ⟨h, hb'⟩)]
  choose! u huW hu1 hu0 using hex
  let w (b : Fin n) : Fin n → k := if b ∈ B then u b else 0
  have hw (b : Fin n) (hb : b ∈ B) : w b = u b := ite_eq_left hb
  have hw' (b : Fin n) (hb : b ∉ B) : w b = 0 := ite_eq_right hb
  have hwW (b : Fin n) : w b ∈ W := by
    by_cases hb : b ∈ B
    · rw [hw b hb]; exact huW b hb
    · rw [hw' b hb]; exact W.zero_mem
  refine ⟨w, hwW, fun c hc => ?_, fun b => ?_, fun τ hτ b i => ?_⟩
  · have h1 : c = ∑ b ∈ B, c b • w b := by
      rw [← sub_eq_zero]
      refine hB _ (W.sub_mem hc (W.sum_mem fun b _ => W.smul_mem _ (hwW b))) fun b hb => ?_
      rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single b]
      · simp [hw b hb, hu1 b hb]
      · intro b' hb' hne
        simp [hw b' hb', hu0 b' hb' b hb hne.symm]
      · exact fun h => absurd hb h
    rw [h1]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  · by_cases hb : b ∈ B
    · rw [hw b hb, affineHeight_of_one ⟨b, hu1 b hb⟩]
      refine projectiveHeight_le_of_kernel
        (R := R ∪ (fun b' => Pi.single b' (1 : k)) '' (B.erase b : Set (Fin n))) hT0 ?_ ?_ ?_ ?_
      · rintro x (hx | ⟨b', -, rfl⟩)
        · exact hR x hx
        · refine le_trans (le_of_eq ?_) hT0
          have h1 : projectiveHeight (Pi.single b' (1 : k) : Fin n → k) ≤ 0 := by
            have h2 := Emb.projectiveHeight_le (K := k) (x := (Pi.single b' (1 : k) : Fin n → k))
              (Set.finite_range _) (by simp) (Emb.light_arch 0) fun v i => by
                by_cases h : i = b'
                · subst h; simp [Emb.arch]
                · simp [h]
            rwa [Emb.mean_arch] at h2
          exact le_antisymm h1 (projectiveHeight_nonneg _)
      · intro h
        have := hu1 b hb
        simp [h] at this
      · rintro x (hx | ⟨b', hb', rfl⟩)
        · exact huW b hb x hx
        · have h1 := Finset.mem_erase.mp (Finset.mem_coe.mp hb')
          simpa [Pi.single_apply] using hu0 b hb b' h1.2 h1.1
      · intro c hc
        refine ⟨c b, ?_⟩
        rw [← sub_eq_zero]
        refine hB _ (W.sub_mem (fun x hx => hc x (.inl hx)) (W.smul_mem _ (huW b hb)))
          fun b' hb' => ?_
        by_cases h : b' = b
        · subst h; simp [hu1 b' hb]
        · have h1 := hc _ (.inr ⟨b', Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨h, hb'⟩), rfl⟩)
          have h2 : c b' = 0 := by simpa [Pi.single_apply] using h1
          simp [h2, hu0 b hb b' hb' h]
    · rw [hw' b hb]
      have : affineHeight (0 : Fin n → k) = 0 := affineHeight_zero
      rw [this]
      have : (1 : ℝ) ≤ n.factorial := Nat.one_le_cast.mpr (Nat.succ_le_of_lt n.factorial_pos)
      exact add_nonneg (Real.log_nonneg this) (mul_nonneg n.cast_nonneg hT0)
  · by_cases hb : b ∈ B
    · have h1 : (fun i => τ (w b i)) - w b = 0 := by
        refine hB _ (W.sub_mem (hτ _ (hwW b)) (hwW b)) fun b' hb' => ?_
        by_cases h : b' = b
        · subst h; simp [hw b' hb, hu1 b' hb]
        · simp [hw b hb, hu0 b hb b' hb' h]
      exact sub_eq_zero.mp (congrFun h1 i)
    · simp [hw' b hb]

/-- The small spanning families of `exists_small_basis` for any finite set of unknowns. -/
theorem exists_small_solutions {ι : Type} [Fintype ι] (R : Set (ι → k)) {T : ℝ} (hT0 : 0 ≤ T)
    (hR : ∀ x ∈ R, projectiveHeight x ≤ T) :
    ∃ w : ι → ι → k, (∀ b, ∀ x ∈ R, ∑ i, x i * w b i = 0) ∧
      (∀ c : ι → k, (∀ x ∈ R, ∑ i, x i * c i = 0) → c ∈ Submodule.span k (Set.range w)) ∧
      (∀ b, affineHeight (w b) ≤ Real.log (Fintype.card ι).factorial + Fintype.card ι * T) ∧
      ∀ τ : k →+* k, (∀ c : ι → k, (∀ x ∈ R, ∑ i, x i * c i = 0) →
        ∀ x ∈ R, ∑ i, x i * τ (c i) = 0) → ∀ b i, τ (w b i) = w b i := by
  let e := Fintype.equivFin ι
  obtain ⟨w, h1, h2, h3, h4⟩ := exists_small_basis ((fun x => x ∘ e.symm) '' R) hT0 (by
    rintro _ ⟨x, hx, rfl⟩
    refine le_trans (le_of_eq (projectiveHeight_congr ?_)) (hR x hx)
    rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ])
  have hs (x c : ι → k) : ∑ i, (x ∘ e.symm) i * (c ∘ e.symm) i = ∑ i, x i * c i :=
    e.symm.sum_comp fun i => x i * c i
  refine ⟨fun b => w (e b) ∘ e, fun b x hx => ?_, fun c hc => ?_, fun b => ?_, fun τ hτ b i => ?_⟩
  · rw [← hs, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
    exact h1 _ _ ⟨x, hx, rfl⟩
  · have h5 := h2 (c ∘ e.symm) (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hs]
      exact hc x hx)
    have h6 := Submodule.mem_map_of_mem (f := LinearMap.funLeft k k e) h5
    rw [Submodule.map_span, ← Set.range_comp] at h6
    have h7 : LinearMap.funLeft k k e (c ∘ e.symm) = c := funext fun i => by simp
    rw [h7] at h6
    refine Submodule.span_mono ?_ h6
    rintro _ ⟨b, rfl⟩
    exact ⟨e.symm b, by simp; rfl⟩
  · refine le_trans (le_of_eq (affineHeight_congr ?_)) (h3 (e b))
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
  · refine h4 τ (fun c hc => ?_) (e b) (e i)
    rintro _ ⟨x, hx, rfl⟩
    have h5 := hτ (c ∘ e) (fun y hy => by
      rw [← hs, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
      exact hc _ ⟨y, hy, rfl⟩) x hx
    rw [← hs] at h5
    simpa using h5

end SectionConjecture.Phase2.MinimalProducts
