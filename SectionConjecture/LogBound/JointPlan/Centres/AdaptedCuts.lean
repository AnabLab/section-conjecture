import SectionConjecture.LogBound.JointPlan.Centres.SelectedCuts

/-!
# A common cut from the integral moving diagram

For the two sides of the nominated display apply the criterion independently,
before the level and the lift are read. See trmark 7–31 and Proof-RankTable,
"Two integral lifting steps".
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet Matrix
open FlagInterpolation MarkedWires Restriction Restriction.Basis MeasuredFlags

variable {W : FI} {h d R : ℕ} {band : CentralBand}

/-- The forgotten columns of the moving matrix are fixed by the kernel projector, since the
forgotten rows of the retraction are a left inverse of these columns. -/
theorem Restriction.Basis.sum_moving_project_moving {a : Restriction W h d R}
    (b : a.Basis) (i : W.α) (k : a.forgotten.α) :
    ∑ j, (∑ z : a.forgotten.α, b.moving i (.inl z) * b.project (.inl z) j) *
      b.moving j (.inl k) = b.moving i (.inl k) := by
  have h (z : a.forgotten.α) : ∑ j, b.project (.inl z) j * b.moving j (.inl k) =
      (1 : Matrix (Source a.forgotten h d R) (Source a.forgotten h d R) ℤ)
        (.inl z) (.inl k) := by
    rw [← b.project_moving, Matrix.mul_apply]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h, Matrix.one_apply, Sum.inl.injEq]
  simp

/-- The kernel projector preserves the relevant low rows if the entries from
low to high vanish. The restricted matrix then has only unit nonzero Smith factors. -/
theorem Restriction.Basis.saturatedCuts_of_projector {a : Restriction W h d R}
    (b : a.Basis) (μ : W.α → ℝ)
    (low : ∀ (c : Request h d ⊕ Coeff h d R) (i j : W.α),
      movingWeight c < μ i → μ j ≤ movingWeight c →
        ∑ z : a.forgotten.α, b.moving i (.inl z) * b.project (.inl z) j = 0) :
    b.SaturatedCuts μ := by
  intro c
  refine (saturated_range_iff_exists_matrix _).mpr
    ⟨b.project.submatrix Sum.inl Subtype.val, ?_⟩
  ext i k
  simp only [Matrix.mul_apply, highRows, Matrix.submatrix_apply]
  rw [← b.sum_moving_project_moving i.val k,
    ← Fintype.sum_subtype_add_sum_subtype (fun j => movingWeight c < μ j), left_eq_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [low c i.val j.val i.property (not_lt.mp j.property), zero_mul]

/-- If every nonzero entry of the moving matrix sends a source coordinate of weight `w j`
to a row of marker at most `w j`, the complex moving map respects the cutoffs. -/
theorem Restriction.Basis.moving_mulVec_mem_cutoff {a : Restriction W h d R}
    (b : a.Basis) {μ : W.α → ℝ} {w : Source a.forgotten h d R → ℝ}
    (down : ∀ i j, b.moving i j ≠ 0 → μ i ≤ w j) {r : ℝ}
    {y : Source a.forgotten h d R → ℂ} (hy : y ∈ cutoff w r) :
    b.moving.map (Int.cast : ℤ → ℂ) *ᵥ y ∈ cutoff μ r := by
  intro i hi
  rw [Matrix.mulVec_apply_eq_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : b.moving i j = 0
  · rw [Matrix.map_apply, hj, Int.cast_zero, zero_mul]
  · rw [hy j (hi.trans_le (down i j hj)), mul_zero]

/-- If every nonzero entry of the retraction reads a row of marker at least `w j` into a
source coordinate of weight `w j`, the complex retraction respects the cutoffs. -/
theorem Restriction.Basis.project_mulVec_mem_cutoff {a : Restriction W h d R}
    (b : a.Basis) {μ : W.α → ℝ} {w : Source a.forgotten h d R → ℝ}
    (back : ∀ j i, b.project j i ≠ 0 → w j ≤ μ i) {r : ℝ}
    {x : W.α → ℂ} (hx : x ∈ cutoff μ r) :
    b.project.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ cutoff w r := by
  intro j hj
  rw [Matrix.mulVec_apply_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : b.project j i = 0
  · rw [Matrix.map_apply, hi, Int.cast_zero, zero_mul]
  · rw [hx i (hj.trans_le (back j i hi)), mul_zero]

/-- The integral retraction recovers the source coordinates of a complex moving vector. -/
theorem Restriction.Basis.project_movingVector {a : Restriction W h d R}
    (b : a.Basis) (z : a.forgotten.α → ℂ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ) :
    b.project.map (Int.cast : ℤ → ℂ) *ᵥ b.movingVector z P D =
      Sum.elim z (Sum.elim P D) := by
  rw [movingVector, Matrix.mulVec_mulVec]
  change (b.project.map (Int.castRingHom ℂ) * b.moving.map (Int.castRingHom ℂ)) *ᵥ _ = _
  rw [← Matrix.map_mul, b.project_moving, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mulVec]

/-- In a weight-adapted integral basis a complex moving vector lies in a cutoff exactly
when its source coordinates lie in the cutoff for the source weights. -/
theorem Restriction.Basis.movingVector_mem_cutoff_iff {a : Restriction W h d R}
    (b : a.Basis) {μ : W.α → ℝ} {w : Source a.forgotten h d R → ℝ}
    (down : ∀ i j, b.moving i j ≠ 0 → μ i ≤ w j)
    (back : ∀ j i, b.project j i ≠ 0 → w j ≤ μ i) (r : ℝ) (z : a.forgotten.α → ℂ)
    (P : Request h d → ℂ) (D : Coeff h d R → ℂ) :
    b.movingVector z P D ∈ cutoff μ r ↔ Sum.elim z (Sum.elim P D) ∈ cutoff w r := by
  refine ⟨fun hv => ?_, b.moving_mulVec_mem_cutoff down⟩
  rw [← b.project_movingVector z P D]
  exact b.project_mulVec_mem_cutoff back hv

/-- A weight-adapted choice of integral columns and retraction supplies the
exact input to the two sides of PhysicalLayer.centres_of_cuts. -/
theorem WireSide.cut_of_adapted (s : WireSide W h d R band) (μ : W.α → ℝ)
    (down : ∀ i j, s.basis.moving i j ≠ 0 →
      μ i ≤ Sum.elim s.forgotten movingWeight j)
    (back : ∀ j i, s.basis.project j i ≠ 0 →
      Sum.elim s.forgotten movingWeight j ≤ μ i) :
    ∃ u : s.Cut, u.marker = μ := by
  have hcut := s.basis.movingVector_mem_cutoff_iff down back
  have kernel (r : ℝ) (z : s.source.forgotten.α → ℂ) :
      s.basis.movingVector z 0 0 ∈ cutoff μ r ↔ z ∈ cutoff s.forgotten r := by
    rw [hcut]
    refine ⟨fun hz k hk => hz (.inl k) hk, ?_⟩
    rintro hz (k | j) hj
    · exact hz k hj
    · cases j <;> rfl
  have lift (c : Request h d ⊕ Coeff h d R) :
      ∃ z, s.basis.movingVector z (unitP c) (unitD c) ∈ cutoff μ (movingWeight c) := by
    refine ⟨0, (hcut _ _ _ _).mpr ?_⟩
    rintro (k | j) hj
    · rfl
    · have he : Sum.elim (unitP c) (unitD c) j = if c = j then 1 else 0 := by
        cases j <;> rfl
      refine he.trans (ite_eq_right ?_)
      rintro rfl
      exact lt_irrefl _ hj
  have low (c : Request h d ⊕ Coeff h d R) (i j : W.α) (hi : movingWeight c < μ i)
      (hj : μ j ≤ movingWeight c) :
      ∑ z, s.basis.moving i (.inl z) * s.basis.project (.inl z) j = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    by_contra hz
    have h₁ := down i (.inl z) (left_ne_zero_of_mul hz)
    have h₂ := back (.inl z) j (right_ne_zero_of_mul hz)
    simp only [Sum.elim_inl] at h₁ h₂
    linarith
  exact ⟨⟨μ, MovingCuts.of_columns s.basis kernel
    (fun r z P D hz c hc => (hcut r z P D).mp hz (.inr c) hc) lift,
    s.basis.saturatedCuts_of_projector μ low⟩, rfl⟩

end
end SectionConjecture.LogBound.JointPlan.Centres
