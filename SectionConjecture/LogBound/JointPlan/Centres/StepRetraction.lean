import SectionConjecture.LogBound.JointPlan.Centres.Simultaneous

/-!
# A bounded step retraction from an adapted basis

Lemma 17.1 (`lem:table`), the common upper rows; "A section on the output image" in
`blueprint/Proof-RankTable.md`. At one flag level `F`, take an invertible `M` whose columns
display `F`, the raw kernel `Z` and the preliminary restriction `H`, all three as coordinate
subspaces (`Simultaneous`). Let `V` present the ambient vectors of `H` by parameters `(z, q)`,
and let `ρ` be a retraction on the `q` parameters onto the zero-output restriction `S`,
preserving the image condition `A` of `F`. Then

  `R = (1 - (1 - Π_Z) Φ) Π_H`, with `Φ (V (z, q)) = V (0, q - ρ q)`,

fixes `S` pointwise and maps `F` into `F ∩ S`. For a chart `G` onto `S` with left inverse `L`,
`r = L R` has `r G = 1` and maps `F` into the pullback of `F`. This is the input of
`QuotientTest.of_step_retraction`. The entries of `r` are bounded by an explicit polynomial in
the entries of `M`, `M⁻¹`, `V`, its left inverse, `ρ` and `L`.

For the full row take `S = H` and `ρ = 1`. For the dormant flag take `ρ` the zero-output
projection.

* `entrySum`, `coordProj`, `Shows.adapted`;
* `exists_left_inverse`: a bounded left inverse of an injective integer matrix;
* `exists_step_retraction`.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Matrix

section EntrySum

variable {m n l : Type} [Fintype m] [Fintype n] [Fintype l]

/-- The sum of the norms of all the entries. It bounds every entry and is submultiplicative. -/
def entrySum (A : Matrix m n ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖

theorem entrySum_nonneg (A : Matrix m n ℂ) : 0 ≤ entrySum A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_le_entrySum (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ entrySum A := by
  classical
  calc ‖A i j‖ ≤ ∑ j', ‖A i j'‖ :=
        Finset.single_le_sum (f := fun j' => ‖A i j'‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ j)
    _ ≤ entrySum A :=
        Finset.single_le_sum (f := fun i' => ∑ j', ‖A i' j'‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem entrySum_mul (A : Matrix m n ℂ) (B : Matrix n l ℂ) :
    entrySum (A * B) ≤ entrySum A * entrySum B := by
  unfold entrySum
  calc ∑ i, ∑ k, ‖(A * B) i k‖ ≤ ∑ i, ∑ k, ∑ j, ‖A i j‖ * ‖B j k‖ := by
        gcongr with i _ k _
        rw [mul_apply]
        refine (norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum fun j _ => (norm_mul _ _).le
    _ ≤ ∑ i, ∑ k, ∑ j, ‖A i j‖ * ∑ j', ‖B j' k‖ := by
        gcongr with i _ k _ j _
        exact Finset.single_le_sum (f := fun j' => ‖B j' k‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ j)
    _ = ∑ i, ∑ j, ‖A i j‖ * ∑ k, ∑ j', ‖B j' k‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, ‖A i j‖ * ∑ j', ∑ k, ‖B j' k‖ := by
        rw [Finset.sum_comm (f := fun k j' => ‖B j' k‖)]
    _ = (∑ i, ∑ j, ‖A i j‖) * ∑ j', ∑ k, ‖B j' k‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]

theorem entrySum_add (A B : Matrix m n ℂ) : entrySum (A + B) ≤ entrySum A + entrySum B := by
  unfold entrySum
  rw [← Finset.sum_add_distrib]
  gcongr with i _
  rw [← Finset.sum_add_distrib]
  gcongr with j _
  exact norm_add_le _ _

theorem entrySum_sub (A B : Matrix m n ℂ) : entrySum (A - B) ≤ entrySum A + entrySum B := by
  unfold entrySum
  rw [← Finset.sum_add_distrib]
  gcongr with i _
  rw [← Finset.sum_add_distrib]
  gcongr with j _
  exact norm_sub_le _ _

theorem entrySum_le {A : Matrix m n ℂ} {C : ℝ} (h : ∀ i j, ‖A i j‖ ≤ C) :
    entrySum A ≤ Fintype.card m * (Fintype.card n * C) := by
  unfold entrySum
  calc ∑ i, ∑ j, ‖A i j‖ ≤ ∑ _i : m, ∑ _j : n, C := by gcongr with i _ j _; exact h i j
    _ = _ := by simp

theorem entrySum_one [DecidableEq n] : entrySum (1 : Matrix n n ℂ) = Fintype.card n := by
  unfold entrySum
  have h (i : n) : ∑ j, ‖(1 : Matrix n n ℂ) i j‖ = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [one_apply_ne' hj]
    · simp
  simp [h]

theorem entrySum_diagonal_le [DecidableEq n] {d : n → ℂ} (hd : ∀ i, ‖d i‖ ≤ 1) :
    entrySum (diagonal d) ≤ Fintype.card n := by
  unfold entrySum
  have h (i : n) : ∑ j, ‖(diagonal d) i j‖ = ‖d i‖ := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [diagonal_apply_ne _ (Ne.symm hj)]
    · simp
  simp only [h]
  calc ∑ i, ‖d i‖ ≤ ∑ _i : n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hd i
    _ = _ := by simp

theorem entrySum_fromBlocks_zero {L Q : Type} [Fintype L] [Fintype Q] (A : Matrix Q Q ℂ) :
    entrySum (fromBlocks (0 : Matrix L L ℂ) 0 0 A) = entrySum A := by
  unfold entrySum
  simp [Fintype.sum_sum_type]

end EntrySum

section LeftInverse

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The integer adjugate of a matrix with entries at most `C` has entries at most
`n! max(1, C)ⁿ`: each entry is the determinant of a matrix with one row a unit vector. -/
theorem abs_adjugate_le {A : Matrix n n ℤ} {C : ℝ} (hA : ∀ i j, |(A i j : ℝ)| ≤ C) (i j : n) :
    |((A.adjugate i j : ℤ) : ℝ)| ≤ (Fintype.card n).factorial * max 1 C ^ Fintype.card n := by
  classical
  set x : ℤ := max 1 ⌊C⌋
  have hx : ∀ a b, AbsoluteValue.abs ((A.updateRow j (Pi.single i 1)) a b) ≤ x := by
    intro a b
    rw [AbsoluteValue.abs_apply]
    by_cases ha : a = j
    · subst ha
      rw [updateRow_self]
      by_cases hb : b = i
      · subst hb
        simp [x]
      · simp [Pi.single_eq_of_ne hb, x]
    · rw [updateRow_ne ha]
      refine le_max_of_le_right (Int.le_floor.2 ?_)
      exact_mod_cast hA a b
  have h := Matrix.det_le hx
  rw [← adjugate_apply, nsmul_eq_mul] at h
  have hxC : (x : ℝ) ≤ max 1 C := by
    simp only [x, Int.cast_max, Int.cast_one]
    exact max_le_max le_rfl (Int.floor_le C)
  have hx0 : (0 : ℝ) ≤ x := by
    simp only [x, Int.cast_max, Int.cast_one]
    exact zero_le_one.trans (le_max_left _ _)
  calc |((A.adjugate i j : ℤ) : ℝ)| = ((|A.adjugate i j| : ℤ) : ℝ) := by push_cast; rfl
    _ ≤ (((Fintype.card n).factorial : ℤ) * x ^ Fintype.card n : ℤ) := by exact_mod_cast h
    _ ≤ _ := by
        push_cast
        gcongr

/-- **A bounded left inverse.** An injective integer matrix with entries at most `C` has a
complex left inverse with entries at most `n! max(1, C)ⁿ`: invert a square submatrix of
nonzero integer determinant by its adjugate (Cramer's rule). -/
theorem exists_left_inverse {A : Matrix m n ℤ} {C : ℝ} (hA : ∀ i j, |(A i j : ℝ)| ≤ C)
    (hinj : Function.Injective (A.map (Int.cast : ℤ → ℂ)).mulVec) :
    ∃ L : Matrix n m ℂ, L * A.map (Int.cast : ℤ → ℂ) = 1 ∧
      ∀ i j, ‖L i j‖ ≤ (Fintype.card n).factorial * max 1 C ^ Fintype.card n := by
  classical
  set Ac := A.map (Int.cast : ℤ → ℂ)
  -- The rows span, so `n` of them are independent.
  have hrank : Ac.rank = Fintype.card n := by
    unfold Matrix.rank
    rw [LinearMap.finrank_range_of_inj (f := Ac.mulVecLin) (by exact hinj),
      Module.finrank_fintype_fun_eq_card]
  have hspan : Submodule.span ℂ (Set.range Ac.row) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← rank_eq_finrank_span_row, hrank, Module.finrank_fintype_fun_eq_card]
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℂ Ac.row
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = Fintype.card n := by
    rw [← finrank_span_eq_card hli, hsp, hspan, finrank_top, Module.finrank_fintype_fun_eq_card]
  let σ := (Fintype.equivOfCardEq hcard).symm
  set s : n → m := a ∘ σ
  have hs : Function.Injective s := ha.comp σ.injective
  set As := Ac.submatrix s id
  have hu : IsUnit As := by
    rw [← linearIndependent_rows_iff_isUnit]
    exact hli.comp σ σ.injective
  have hdet : As.det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  -- The determinant is a nonzero integer.
  have hd : As.det = ((A.submatrix s id).det : ℂ) :=
    (RingHom.map_det (Int.castRingHom ℂ) _).symm
  have hdetZ : (A.submatrix s id).det ≠ 0 := by
    intro h
    apply hdet
    rw [hd, h, Int.cast_zero]
  have hdet1 : 1 ≤ ‖As.det‖ := by
    rw [hd, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hdetZ
  let S : Matrix n m ℂ := Matrix.of fun k j => if s k = j then 1 else 0
  have hSA : S * Ac = As := by
    ext k j
    simp [S, mul_apply, As]
  refine ⟨As⁻¹ * S, ?_, fun i j => ?_⟩
  · rw [Matrix.mul_assoc, hSA, nonsing_inv_mul As ((isUnit_iff_isUnit_det _).mp hu)]
  · have hB : 0 ≤ ((Fintype.card n).factorial : ℝ) * max 1 C ^ Fintype.card n := by
      have : (0 : ℝ) ≤ max 1 C := zero_le_one.trans (le_max_left _ _)
      positivity
    -- Each entry of the inverse is an adjugate entry divided by the determinant.
    have hinv (k : n) : ‖As⁻¹ i k‖ ≤ (Fintype.card n).factorial * max 1 C ^ Fintype.card n := by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv]
      have had : As.adjugate i k = ((A.submatrix s id).adjugate i k : ℂ) :=
        congrFun (congrFun (RingHom.map_adjugate (Int.castRingHom ℂ) (A.submatrix s id)).symm
          i) k
      rw [had, Complex.norm_intCast]
      calc ‖As.det‖⁻¹ * |(((A.submatrix s id).adjugate i k : ℤ) : ℝ)|
          ≤ 1 * |(((A.submatrix s id).adjugate i k : ℤ) : ℝ)| := by
            gcongr
            exact inv_le_one_of_one_le₀ hdet1
        _ ≤ _ := by
            rw [one_mul]
            exact abs_adjugate_le (fun a b => hA (s a) b) i k
    by_cases hj : ∃ k, s k = j
    · obtain ⟨k, rfl⟩ := hj
      have : (As⁻¹ * S) i (s k) = As⁻¹ i k := by
        rw [mul_apply, Finset.sum_eq_single k]
        · simp [S]
        · intro k' _ hk'
          simp [S, hs.ne hk']
        · simp
      rw [this]
      exact hinv k
    · push Not at hj
      have : (As⁻¹ * S) i j = 0 := by
        rw [mul_apply]
        exact Finset.sum_eq_zero fun k _ => by simp [S, hj k]
      rw [this, norm_zero]
      exact hB

end LeftInverse

section Projection

variable {T : Type} [Fintype T] [DecidableEq T]

open Classical in
/-- The projection onto the columns in `J` of an invertible `M`, along the other columns. -/
def coordProj (M : Matrix T T ℂ) (J : Set T) : Matrix T T ℂ :=
  M * diagonal (fun j => if j ∈ J then 1 else 0) * M⁻¹

/-- Keep the coordinates in `J`. -/
def keepCoords (J : Set T) (x : T → ℂ) : T → ℂ :=
  open Classical in fun j => if j ∈ J then x j else 0

theorem coordProj_mulVec (M : Matrix T T ℂ) (J : Set T) (y : T → ℂ) :
    coordProj M J *ᵥ y = M *ᵥ keepCoords J (M⁻¹ *ᵥ y) := by
  classical
  unfold coordProj keepCoords
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  funext j
  rw [mulVec_diagonal]
  split_ifs <;> simp

variable {M : Matrix T T ℂ} (hM : IsUnit M)
include hM

theorem mulVec_inv_mulVec (y : T → ℂ) : M *ᵥ (M⁻¹ *ᵥ y) = y := by
  rw [mulVec_mulVec, mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM), one_mulVec]

/-- A coordinate projection preserves every subspace displayed by `M`. -/
theorem coordProj_mem {V : Set (T → ℂ)} {J' : Set T}
    (hV : ∀ x, M *ᵥ x ∈ V ↔ ∀ j ∉ J', x j = 0) (J : Set T) {y : T → ℂ} (hy : y ∈ V) :
    coordProj M J *ᵥ y ∈ V := by
  classical
  rw [coordProj_mulVec, hV]
  have h := (hV (M⁻¹ *ᵥ y)).1 (by rwa [mulVec_inv_mulVec hM])
  intro j hj
  simp [keepCoords, h j hj]

omit hM in
/-- The projection lands in the subspace of the columns in `J`. -/
theorem coordProj_range {V : Set (T → ℂ)} {J : Set T}
    (hV : ∀ x, M *ᵥ x ∈ V ↔ ∀ j ∉ J, x j = 0) (y : T → ℂ) : coordProj M J *ᵥ y ∈ V := by
  classical
  rw [coordProj_mulVec, hV]
  intro j hj
  simp [keepCoords, hj]

/-- The projection fixes the subspace of the columns in `J`. -/
theorem coordProj_fix {V : Set (T → ℂ)} {J : Set T}
    (hV : ∀ x, M *ᵥ x ∈ V ↔ ∀ j ∉ J, x j = 0) {y : T → ℂ} (hy : y ∈ V) :
    coordProj M J *ᵥ y = y := by
  classical
  have h := (hV (M⁻¹ *ᵥ y)).1 (by rwa [mulVec_inv_mulVec hM])
  have hk : keepCoords J (M⁻¹ *ᵥ y) = M⁻¹ *ᵥ y := by
    funext j
    by_cases hj : j ∈ J
    · simp [keepCoords, hj]
    · simp [keepCoords, hj, h j hj]
  rw [coordProj_mulVec, hk, mulVec_inv_mulVec hM]

omit hM in
open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation in
/-- A basis showing a filtration displays each of its levels. -/
theorem Shows.adapted {F : Tape ℂ T} {d : T → ℤ} (h : Shows F d M) (t : ℤ) :
    Adapted M (F t : Set (T → ℂ)) := by
  refine ⟨{j | ¬ d j < t}, fun x => ?_⟩
  have hinj : Function.Injective M.mulVec := by
    intro a b hab
    have hu := (isUnit_iff_isUnit_det M).mp h.unit
    rw [← one_mulVec a, ← one_mulVec b, ← nonsing_inv_mul M hu, ← mulVec_mulVec,
      ← mulVec_mulVec, hab]
  rw [← h.eq]
  change M *ᵥ x ∈ (Submodule.pi {i | d i < t} (fun _ => ⊥)).map M.mulVecLin ↔ _
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = x := hinj hyx
    subst this
    intro j hj
    simpa using hy j (show d j < t by simpa using hj)
  · intro hx
    refine ⟨x, ?_, rfl⟩
    intro j hj
    simpa using hx j (by simpa using hj)

omit hM in
theorem entrySum_coordProj_le (J : Set T) :
    entrySum (coordProj M J) ≤ entrySum M * Fintype.card T * entrySum M⁻¹ := by
  classical
  unfold coordProj
  refine (entrySum_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (entrySum_nonneg _))
  refine (entrySum_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (entrySum_nonneg _))
  exact entrySum_diagonal_le fun j => by split_ifs <;> simp

end Projection

section Retraction

variable {T L Q D : Type} [Fintype T] [DecidableEq T] [Fintype L] [DecidableEq L]
  [Fintype Q] [DecidableEq Q] [Fintype D] [DecidableEq D]

/-- The parameter vector `(z, q)`. -/
abbrev paramVec (z : L → ℂ) (q : Q → ℂ) : L ⊕ Q → ℂ := Sum.elim z q

/-- **A bounded step retraction.** See the module docstring. The bound is explicit in the
entries of all the matrices involved. -/
theorem exists_step_retraction
    {M : Matrix T T ℂ} (hM : IsUnit M)
    {V : Matrix T (L ⊕ Q) ℂ} {Lv : Matrix (L ⊕ Q) T ℂ} (hLv : Lv * V = 1)
    {Rq Sq : (Q → ℂ) → Prop} (hSR : ∀ q, Sq q → Rq q)
    (hZ : Adapted M (Set.range fun z => V *ᵥ paramVec z 0))
    (hH : Adapted M {y | ∃ z q, Rq q ∧ y = V *ᵥ paramVec z q})
    {F : Submodule ℂ (T → ℂ)} (hF : Adapted M (F : Set (T → ℂ)))
    {A : (Q → ℂ) → Prop} (image : ∀ q, (∃ z, V *ᵥ paramVec z q ∈ F) ↔ A q)
    {ρ : Matrix Q Q ℂ} (fix : ∀ q, Sq q → ρ *ᵥ q = q)
    (into : ∀ q, Rq q → A q → Sq (ρ *ᵥ q) ∧ A (ρ *ᵥ q))
    {G : Matrix T D ℂ} {Lg : Matrix D T ℂ} (hLg : Lg * G = 1)
    (range : ∀ y, (∃ x, G *ᵥ x = y) ↔ ∃ z q, Sq q ∧ y = V *ᵥ paramVec z q) :
    ∃ r : Matrix D T ℂ, r * G = 1 ∧ (∀ y ∈ F, G *ᵥ (r *ᵥ y) ∈ F) ∧
      entrySum r ≤ entrySum Lg *
        ((Fintype.card T + (Fintype.card T + entrySum M * Fintype.card T * entrySum M⁻¹) *
          (entrySum V * (Fintype.card Q + entrySum ρ) * entrySum Lv)) *
          (entrySum M * Fintype.card T * entrySum M⁻¹)) := by
  obtain ⟨JZ, hJZ⟩ := hZ
  obtain ⟨JH, hJH⟩ := hH
  obtain ⟨JF, hJF⟩ := hF
  set PZ := coordProj M JZ
  set PH := coordProj M JH
  set Φ : Matrix T T ℂ :=
    V * fromBlocks (0 : Matrix L L ℂ) (0 : Matrix L Q ℂ) (0 : Matrix Q L ℂ) (1 - ρ) * Lv
  set Rm : Matrix T T ℂ := (1 - (1 - PZ) * Φ) * PH
  have hLvV (z : L → ℂ) (q : Q → ℂ) : Lv *ᵥ (V *ᵥ paramVec z q) = paramVec z q := by
    rw [mulVec_mulVec, hLv, one_mulVec]
  have hΦ (z : L → ℂ) (q : Q → ℂ) : Φ *ᵥ (V *ᵥ paramVec z q) = V *ᵥ paramVec 0 (q - ρ *ᵥ q) := by
    simp only [Φ]
    rw [← mulVec_mulVec, hLvV, ← mulVec_mulVec, fromBlocks_mulVec]
    congr 1
    funext j
    cases j <;> simp [sub_mulVec]
  -- Elements of `Z` and their fixing by `PZ`.
  have hZmem (z : L → ℂ) : V *ᵥ paramVec z 0 ∈ Set.range fun z => V *ᵥ paramVec z 0 := ⟨z, rfl⟩
  have hRm (y : T → ℂ) :
      Rm *ᵥ y = PH *ᵥ y - (1 - PZ) *ᵥ (Φ *ᵥ (PH *ᵥ y)) := by
    simp only [Rm]
    rw [← mulVec_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec]
  -- `Rm` fixes the range of the chart.
  have hfixS (x : D → ℂ) : Rm *ᵥ (G *ᵥ x) = G *ᵥ x := by
    obtain ⟨z, q, hq, hy⟩ := (range _).1 ⟨x, rfl⟩
    have hH' : G *ᵥ x ∈ {y | ∃ z q, Rq q ∧ y = V *ᵥ paramVec z q} := ⟨z, q, hSR q hq, hy⟩
    rw [hRm, coordProj_fix hM hJH hH', hy, hΦ, fix q hq, sub_self]
    have h0 : paramVec (0 : L → ℂ) (0 : Q → ℂ) = 0 := by funext j; cases j <;> rfl
    rw [h0, mulVec_zero, mulVec_zero, sub_zero]
  -- `Rm` maps `F` into `F ∩ S`.
  have hmapF (y : T → ℂ) (hy : y ∈ F) :
      Rm *ᵥ y ∈ F ∧ ∃ z q, Sq q ∧ Rm *ᵥ y = V *ᵥ paramVec z q := by
    have hy' : PH *ᵥ y ∈ F := coordProj_mem hM hJF JH hy
    obtain ⟨z, q, hq, hzq⟩ := coordProj_range hJH y
    have hA : A q := (image q).1 ⟨z, hzq ▸ hy'⟩
    obtain ⟨hS, hA'⟩ := into q hq hA
    obtain ⟨z', hz'⟩ := (image _).2 hA'
    -- The difference with the lift of `ρ q` lies in `F`.
    set w := PH *ᵥ y - V *ᵥ paramVec z' (ρ *ᵥ q)
    have hw : w ∈ F := F.sub_mem hy' hz'
    have hwe : w = V *ᵥ paramVec 0 (q - ρ *ᵥ q) + V *ᵥ paramVec (z - z') 0 := by
      rw [show w = PH *ᵥ y - V *ᵥ paramVec z' (ρ *ᵥ q) from rfl, hzq, ← mulVec_sub, ← mulVec_add]
      congr 1
      funext j
      cases j <;> simp
    have hPZ0 : PZ *ᵥ (V *ᵥ paramVec (z - z') 0) = V *ᵥ paramVec (z - z') 0 :=
      coordProj_fix hM hJZ (hZmem _)
    have hkey : (1 - PZ) *ᵥ (Φ *ᵥ (PH *ᵥ y)) = (1 - PZ) *ᵥ w := by
      rw [hzq, hΦ, hwe, mulVec_add (1 - PZ), sub_mulVec 1 PZ (V *ᵥ paramVec (z - z') 0), hPZ0,
        one_mulVec, sub_self, add_zero]
    obtain ⟨z'', hz''⟩ := coordProj_range hJZ (V *ᵥ paramVec 0 (q - ρ *ᵥ q))
    refine ⟨?_, z + z'', ρ *ᵥ q, hS, ?_⟩
    · rw [hRm, hkey, sub_mulVec, one_mulVec]
      exact F.sub_mem hy' (F.sub_mem hw (coordProj_mem hM hJF JZ hw))
    · rw [hRm, hzq, hΦ, sub_mulVec, one_mulVec, ← hz'']
      simp only [← mulVec_sub]
      congr 1
      funext j
      cases j <;> simp
  refine ⟨Lg * Rm, ?_, ?_, ?_⟩
  · have hRG : Rm * G = G := by
      refine Matrix.ext_iff_mulVec.2 fun x => ?_
      rw [← mulVec_mulVec, hfixS]
    rw [Matrix.mul_assoc, hRG, hLg]
  · intro y hy
    obtain ⟨hF', z, q, hq, he⟩ := hmapF y hy
    obtain ⟨x, hx⟩ := (range _).2 ⟨z, q, hq, he⟩
    rw [← mulVec_mulVec, ← hx, mulVec_mulVec x Lg G, hLg, one_mulVec, hx]
    exact hF'
  · have hΦb : entrySum Φ ≤ entrySum V * (Fintype.card Q + entrySum ρ) * entrySum Lv := by
      refine (entrySum_mul _ _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (entrySum_nonneg _)
      refine (entrySum_mul _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (entrySum_nonneg _)
      rw [entrySum_fromBlocks_zero]
      refine (entrySum_sub _ _).trans ?_
      rw [entrySum_one]
    have hPZ := entrySum_coordProj_le (M := M) JZ
    have hPH := entrySum_coordProj_le (M := M) JH
    have hb : 0 ≤ entrySum M * Fintype.card T * entrySum M⁻¹ :=
      mul_nonneg (mul_nonneg (entrySum_nonneg _) (Nat.cast_nonneg _)) (entrySum_nonneg _)
    have hTb : 0 ≤ (Fintype.card T : ℝ) + entrySum M * Fintype.card T * entrySum M⁻¹ :=
      add_nonneg (Nat.cast_nonneg _) hb
    have hc : 0 ≤ entrySum V * (Fintype.card Q + entrySum ρ) * entrySum Lv :=
      mul_nonneg (mul_nonneg (entrySum_nonneg _) (add_nonneg (Nat.cast_nonneg _)
        (entrySum_nonneg _))) (entrySum_nonneg _)
    refine (entrySum_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (entrySum_nonneg _))
    refine (entrySum_mul _ _).trans (mul_le_mul ?_ hPH (entrySum_nonneg _)
      (add_nonneg (Nat.cast_nonneg _) (mul_nonneg hTb hc)))
    refine (entrySum_sub _ _).trans ?_
    rw [entrySum_one]
    refine add_le_add le_rfl ?_
    refine (entrySum_mul _ _).trans (mul_le_mul ?_ hΦb (entrySum_nonneg _) hTb)
    refine (entrySum_sub _ _).trans ?_
    rw [entrySum_one]
    exact add_le_add le_rfl hPZ

end Retraction

end
end SectionConjecture.LogBound.JointPlan.Centres
