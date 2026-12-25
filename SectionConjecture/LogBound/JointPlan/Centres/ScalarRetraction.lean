import SectionConjecture.LogBound.JointPlan.Centres.RowRetraction

/-!
# Step retractions of the scalar upper row charts

Lemma 17.1 (`lem:table`), `blueprint/Proof-RankTable.md`, "A section on the output image": "For
the scalar rows restrict this calculation to the scalar copy with its induced flags", and "For
scalar rows `H` and `Z` are disjoint coordinate subspaces in that basis, so `Π_Z v = 0`".

On the scalar rows `CX` and `C` the preliminary space `H` of `.scalar` has no kernel coordinate,
so the chart does not contain the raw kernel `Z` and `exists_step_retraction` does not apply.
Here `R = (1 - Φ) Π_H` already maps `F` into `F ∩ S`: a lift `V (z, ρ q)` in `F` loses its kernel
part under `1 - Π_Z`, since `Π_Z` kills `H` (`coordProj_eq_zero`).

* `exists_scalar_retraction`: the bounded step retraction for a chart onto `S ⊆ H` with
  `H ∩ Z = 0`;
* `Retracts.inr`: a retraction on the long list of a chart through the scalar coordinates gives
  one on the scalar list for the induced flag (`ScalarCopy.Shared`);
* `retracts_cx_active`, `retracts_cx_dormant`, `retracts_c_active`, `retracts_c_dormant`: the
  charts `select cxLabels` and `select cLabels` of `cxChart` and `cChart`.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups FlagInterpolation
open Matrix

section Retraction

variable {T L Q D : Type} [Fintype T] [DecidableEq T] [Fintype L] [DecidableEq L]
  [Fintype Q] [DecidableEq Q] [Fintype D] [DecidableEq D]

/-- If two subspaces displayed by one invertible basis meet only in zero, the coordinate
projection onto the first kills the second. -/
theorem coordProj_eq_zero {M : Matrix T T ℂ} (hM : IsUnit M) {Z H : Set (T → ℂ)}
    {JZ JH : Set T} (hZ : ∀ x, M *ᵥ x ∈ Z ↔ ∀ j ∉ JZ, x j = 0)
    (hH : ∀ x, M *ᵥ x ∈ H ↔ ∀ j ∉ JH, x j = 0) (hZH : ∀ y ∈ Z, y ∈ H → y = 0)
    {y : T → ℂ} (hy : y ∈ H) : coordProj M JZ *ᵥ y = 0 := by
  classical
  have hx := (hH (M⁻¹ *ᵥ y)).1 (by rwa [mulVec_inv_mulVec hM])
  rw [coordProj_mulVec]
  refine hZH _ ((hZ _).2 fun j hj => ?_) ((hH _).2 fun j hj => ?_)
  · simp [keepCoords, hj]
  · by_cases hjZ : j ∈ JZ
    · simp [keepCoords, hjZ, hx j hj]
    · simp [keepCoords, hjZ]

/-- **A bounded step retraction for a row disjoint from the kernel.** As
`exists_step_retraction`, but the preliminary space `H` and the chart have kernel coordinate
zero. -/
theorem exists_scalar_retraction
    {M : Matrix T T ℂ} (hM : IsUnit M)
    {V : Matrix T (L ⊕ Q) ℂ} {Lv : Matrix (L ⊕ Q) T ℂ} (hLv : Lv * V = 1)
    {Rq Sq : (Q → ℂ) → Prop} (hSR : ∀ q, Sq q → Rq q)
    (hZ : Adapted M (Set.range fun z => V *ᵥ paramVec z 0))
    (hH : Adapted M {y | ∃ q, Rq q ∧ y = V *ᵥ paramVec 0 q})
    {F : Submodule ℂ (T → ℂ)} (hF : Adapted M (F : Set (T → ℂ)))
    {A : (Q → ℂ) → Prop} (image : ∀ q, (∃ z, V *ᵥ paramVec z q ∈ F) ↔ A q)
    {ρ : Matrix Q Q ℂ} (fix : ∀ q, Sq q → ρ *ᵥ q = q)
    (into : ∀ q, Rq q → A q → Sq (ρ *ᵥ q) ∧ A (ρ *ᵥ q))
    {G : Matrix T D ℂ} {Lg : Matrix D T ℂ} (hLg : Lg * G = 1)
    (range : ∀ y, (∃ x, G *ᵥ x = y) ↔ ∃ q, Sq q ∧ y = V *ᵥ paramVec 0 q) :
    ∃ r : Matrix D T ℂ, r * G = 1 ∧ (∀ y ∈ F, G *ᵥ (r *ᵥ y) ∈ F) ∧
      entrySum r ≤ entrySum Lg *
        ((Fintype.card T + entrySum V * (Fintype.card Q + entrySum ρ) * entrySum Lv) *
          (entrySum M * Fintype.card T * entrySum M⁻¹)) := by
  obtain ⟨JZ, hJZ⟩ := hZ
  obtain ⟨JH, hJH⟩ := hH
  obtain ⟨JF, hJF⟩ := hF
  set PZ := coordProj M JZ
  set PH := coordProj M JH
  set Φ : Matrix T T ℂ :=
    V * fromBlocks (0 : Matrix L L ℂ) (0 : Matrix L Q ℂ) (0 : Matrix Q L ℂ) (1 - ρ) * Lv
  set Rm : Matrix T T ℂ := (1 - Φ) * PH
  have hLvV (z : L → ℂ) (q : Q → ℂ) : Lv *ᵥ (V *ᵥ paramVec z q) = paramVec z q := by
    rw [mulVec_mulVec, hLv, one_mulVec]
  have hΦ (z : L → ℂ) (q : Q → ℂ) : Φ *ᵥ (V *ᵥ paramVec z q) = V *ᵥ paramVec 0 (q - ρ *ᵥ q) := by
    simp only [Φ]
    rw [← mulVec_mulVec, hLvV, ← mulVec_mulVec, fromBlocks_mulVec]
    congr 1
    funext j
    cases j <;> simp [sub_mulVec]
  have hRow (q : Q → ℂ) : (1 - Φ) *ᵥ (V *ᵥ paramVec 0 q) = V *ᵥ paramVec 0 (ρ *ᵥ q) := by
    rw [sub_mulVec, one_mulVec, hΦ, ← mulVec_sub]
    congr 1
    funext j
    cases j <;> simp
  have hRm (y : T → ℂ) : Rm *ᵥ y = (1 - Φ) *ᵥ (PH *ᵥ y) := by
    simp only [Rm]
    rw [← mulVec_mulVec]
  -- The kernel meets the row space only in zero.
  have hZH : ∀ y ∈ (Set.range fun z => V *ᵥ paramVec z (0 : Q → ℂ)),
      y ∈ {y | ∃ q, Rq q ∧ y = V *ᵥ paramVec 0 q} → y = 0 := by
    rintro y ⟨z, rfl⟩ ⟨q, -, hq⟩
    have h := congrArg (Lv *ᵥ ·) hq
    simp only [hLvV] at h
    have hz : z = 0 := funext fun l => congrFun h (.inl l)
    subst hz
    have h0 : paramVec (0 : L → ℂ) (0 : Q → ℂ) = 0 := by funext j; cases j <;> rfl
    show V *ᵥ paramVec 0 0 = 0
    rw [h0, mulVec_zero]
  -- `Rm` fixes the range of the chart.
  have hfixS (x : D → ℂ) : Rm *ᵥ (G *ᵥ x) = G *ᵥ x := by
    obtain ⟨q, hq, hy⟩ := (range _).1 ⟨x, rfl⟩
    have hH' : G *ᵥ x ∈ {y | ∃ q, Rq q ∧ y = V *ᵥ paramVec 0 q} := ⟨q, hSR q hq, hy⟩
    rw [hRm, coordProj_fix hM hJH hH', hy, hRow, fix q hq]
  -- `Rm` maps `F` into `F ∩ S`.
  have hmapF (y : T → ℂ) (hy : y ∈ F) :
      Rm *ᵥ y ∈ F ∧ ∃ q, Sq q ∧ Rm *ᵥ y = V *ᵥ paramVec 0 q := by
    have hy' : PH *ᵥ y ∈ F := coordProj_mem hM hJF JH hy
    obtain ⟨q, hq, hzq⟩ := coordProj_range hJH y
    have hA : A q := (image q).1 ⟨0, hzq ▸ hy'⟩
    obtain ⟨hS, hA'⟩ := into q hq hA
    obtain ⟨z', hz'⟩ := (image _).2 hA'
    have hRy : Rm *ᵥ y = V *ᵥ paramVec 0 (ρ *ᵥ q) := by
      rw [hRm, hzq, hRow]
    refine ⟨?_, ρ *ᵥ q, hS, hRy⟩
    -- Remove the kernel part of the lift.
    have hsplit : V *ᵥ paramVec z' (ρ *ᵥ q) =
        V *ᵥ paramVec z' 0 + V *ᵥ paramVec 0 (ρ *ᵥ q) := by
      rw [← mulVec_add]
      congr 1
      funext j
      cases j <;> simp
    have hPZz : PZ *ᵥ (V *ᵥ paramVec z' 0) = V *ᵥ paramVec z' 0 :=
      coordProj_fix hM hJZ ⟨z', rfl⟩
    have hPZq : PZ *ᵥ (V *ᵥ paramVec 0 (ρ *ᵥ q)) = 0 :=
      coordProj_eq_zero hM hJZ hJH hZH ⟨ρ *ᵥ q, hSR _ hS, rfl⟩
    have hmem := F.sub_mem hz' (coordProj_mem hM hJF JZ hz')
    rw [hsplit, mulVec_add, hPZz, hPZq, add_zero, add_sub_cancel_left] at hmem
    rw [hRy]
    exact hmem
  refine ⟨Lg * Rm, ?_, ?_, ?_⟩
  · have hRG : Rm * G = G := by
      refine Matrix.ext_iff_mulVec.2 fun x => ?_
      rw [← mulVec_mulVec, hfixS]
    rw [Matrix.mul_assoc, hRG, hLg]
  · intro y hy
    obtain ⟨hF', q, hq, he⟩ := hmapF y hy
    obtain ⟨x, hx⟩ := (range _).2 ⟨q, hq, he⟩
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
    have hPH := entrySum_coordProj_le (M := M) JH
    have hc : 0 ≤ entrySum V * (Fintype.card Q + entrySum ρ) * entrySum Lv :=
      mul_nonneg (mul_nonneg (entrySum_nonneg _) (add_nonneg (Nat.cast_nonneg _)
        (entrySum_nonneg _))) (entrySum_nonneg _)
    refine (entrySum_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (entrySum_nonneg _))
    refine (entrySum_mul _ _).trans (mul_le_mul ?_ hPH (entrySum_nonneg _)
      (add_nonneg (Nat.cast_nonneg _) hc))
    refine (entrySum_sub _ _).trans ?_
    rw [entrySum_one]
    exact add_le_add le_rfl hΦb

end Retraction

section Inclusion

variable {I J D : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]

/-- A step retraction of a chart through the second summand gives one of the chart for the
pulled-back flag, with the same entry bound. -/
theorem Retracts.inr {G : Matrix J D ℂ} {F : Submodule ℂ (I ⊕ J → ℂ)} {b : ℝ}
    (h : Retracts (fromRows 0 G) F b) :
    Retracts G (F.comap (matInr I J ℂ).mulVecLin) b := by
  obtain ⟨r, h₁, h₂, h₃⟩ := h
  have hG : matInr I J ℂ * G = fromRows 0 G := by
    rw [matInr, fromRows_mul, Matrix.zero_mul, Matrix.one_mul]
  have hr (a : D) (j : J) : (r * matInr I J ℂ) a j = r a (.inr j) := by
    simp [matInr, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  refine ⟨r * matInr I J ℂ, by rw [Matrix.mul_assoc, hG, h₁], fun y hy => ?_, fun a j => ?_⟩
  · simp only [Submodule.mem_comap, Matrix.mulVecLin_apply] at hy ⊢
    have := h₂ _ hy
    rwa [← hG, ← mulVec_mulVec, mulVec_mulVec y r] at this
  · rw [hr]
    exact h₃ a (.inr j)

omit [Fintype D] in
/-- The transpose of an injective selection is a left inverse. -/
theorem transpose_select_mul {T : Type} [Fintype T] [DecidableEq T] {σ : D → T}
    (hσ : Function.Injective σ) :
    ((select σ).map (Int.cast : ℤ → ℂ))ᵀ * (select σ).map (Int.cast : ℤ → ℂ) = 1 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, select,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (σ j)]
  · by_cases hjk : j = k
    · subst hjk
      simp
    · simp [hjk, Ne.symm (hσ.ne hjk)]
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

end Inclusion

section Row

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
  {c : MarkedWires.Central S K h d}

/-- The scalar preliminary restriction, in the parameters with kernel coordinate zero. -/
theorem preliminary_scalar_eq (e : Presentation c L R) (keepI keepC keepX keepN : Bool) :
    e.preliminary .scalar keepI keepC keepX keepN =
      {y | ∃ q, Restricted .scalar keepI keepC keepX keepN q ∧
        y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec 0 q} := by
  ext y
  simp only [Set.mem_ofPred_eq, centralMatrix_mulVec]
  constructor
  · rintro ⟨z, P, D, I, c', x, n, o, rfl, ⟨rfl, rfl, rfl, rfl⟩, hI, hC, hX, hN⟩
    exact ⟨Param.mk 0 0 0 c' x n o, ⟨⟨rfl, rfl, rfl⟩, hI, hC, hX, hN⟩, rfl⟩
  · rintro ⟨q, ⟨⟨hP, hD, hI0⟩, hI, hC, hX, hN⟩, rfl⟩
    exact ⟨0, _, _, _, _, _, _, _, rfl, ⟨rfl, hP, hD, hI0⟩, hI, hC, hX, hN⟩

/-- On the scalar coordinates the central vector is the literal scalar vector. -/
theorem vector_scalar (e : Presentation c L R) (C : ℂ) (X N : S.inputs.α → ℂ)
    (O : S.output.α → ℂ) :
    e.vector 0 0 0 0 C X N O =
      Sum.elim (0 : S.extra.α → ℂ) (Sum.elim (fun _ => C) (Sum.elim X (Sum.elim N O))) := by
  have h0 : Sum.elim (0 : L.α → ℂ) (Sum.elim (0 : Request h d → ℂ) (0 : Coeff h d R → ℂ)) = 0 := by
    funext j
    rcases j with j | j | j <;> rfl
  funext k
  rcases k with (k | k) | k
  · change ((e.matrix.map (Int.cast : ℤ → ℂ)) *ᵥ Sum.elim (0 : L.α → ℂ)
      (Sum.elim (0 : Request h d → ℂ) (0 : Coeff h d R → ℂ))) k = 0
    rw [h0, mulVec_zero]
    rfl
  · rfl
  · rfl

/-- The polynomial in the bounds of `exists_scalar_retraction`, with one bound `B` on the
entries of the adapted basis and its inverse. -/
def scalarBound (nT nQ : ℕ) (B eV eρ eL eG : ℝ) : ℝ :=
  eG * ((nT + eV * (nQ + eρ) * eL) * ((nT * (nT * B)) * nT * (nT * (nT * B))))

theorem scalarBound_mono {nT nQ : ℕ} {B B' eV eV' eρ eρ' eL eL' eG eG' : ℝ}
    (hB0 : 0 ≤ B) (hB : B ≤ B') (hV0 : 0 ≤ eV) (hV : eV ≤ eV') (hρ0 : 0 ≤ eρ) (hρ : eρ ≤ eρ')
    (hL0 : 0 ≤ eL) (hL : eL ≤ eL') (hG0 : 0 ≤ eG) (hG : eG ≤ eG') :
    scalarBound nT nQ B eV eρ eL eG ≤ scalarBound nT nQ B' eV' eρ' eL' eG' := by
  have := hB0.trans hB
  have := hV0.trans hV
  have := hρ0.trans hρ
  have := hL0.trans hL
  have := hG0.trans hG
  unfold scalarBound
  gcongr ?_ * ((_ + ?_ * (_ + ?_) * ?_) * ((_ * (_ * ?_)) * _ * (_ * (_ * ?_))))

open Classical in
/-- Lemma 17.1, one scalar upper row at one level of one flag: a step retraction of a chart on
the long list with kernel coordinate zero, from the simultaneous frame of the flag. -/
theorem retracts_of_scalar (e : Presentation c L R) {F : Tape ℂ (ListIndex S)} {B : ℝ}
    (hS : Simultaneous e false F B) (t : ℤ) {A : (Param S h d R → ℂ) → Prop}
    (image : ∀ q, e.image (F t) (Param.P q) (Param.D q) (Param.I q) (Param.c q) (Param.x q)
      (Param.n q) (Param.output q) ↔ A q)
    {keepI keepC keepX keepN : Bool} {Sq : (Param S h d R → ℂ) → Prop}
    (hSR : ∀ q, Sq q → Restricted .scalar keepI keepC keepX keepN q)
    {ρ : Matrix (Param S h d R) (Param S h d R) ℂ} (fix : ∀ q, Sq q → ρ *ᵥ q = q)
    (into : ∀ q, Restricted .scalar keepI keepC keepX keepN q → A q →
      Sq (ρ *ᵥ q) ∧ A (ρ *ᵥ q))
    {D : Type} [Fintype D] [DecidableEq D] {G : Matrix (ListIndex S) D ℂ}
    {Lg : Matrix D (ListIndex S) ℂ} (hLg : Lg * G = 1)
    (range : ∀ y, (∃ x, G *ᵥ x = y) ↔ ∃ q, Sq q ∧ y = e.vector 0 (Param.P q) (Param.D q)
      (Param.I q) (Param.c q) (Param.x q) (Param.n q) (Param.output q))
    {Lv : Matrix (L.α ⊕ Param S h d R) (ListIndex S) ℂ}
    (hLv : Lv * (centralMatrix e).map (Int.cast : ℤ → ℂ) = 1) :
    Retracts G (F t) (scalarBound (Fintype.card (ListIndex S)) (Fintype.card (Param S h d R)) B
      (entrySum ((centralMatrix e).map (Int.cast : ℤ → ℂ))) (entrySum ρ) (entrySum Lv)
      (entrySum Lg)) := by
  obtain ⟨dd, M, hshow, hMb, hZ, hpre⟩ := hS
  have hH := hpre rfl .scalar keepI keepC keepX keepN
  rw [preliminary_scalar_eq e] at hH
  have hZ' : Adapted M (Set.range fun z =>
      (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z (0 : Param S h d R → ℂ)) := by
    simp_rw [centralMatrix_mulVec]
    exact hZ
  obtain ⟨r, hrG, hrF, hrb⟩ := exists_scalar_retraction hshow.unit hLv hSR hZ' hH
    (Shows.adapted hshow t) (fun q => by simp_rw [centralMatrix_mulVec]; exact image q) fix into
    hLg (fun y => by simp_rw [centralMatrix_mulVec]; exact range y)
  refine ⟨r, hrG, hrF, fun a b => (norm_le_entrySum r a b).trans (hrb.trans ?_)⟩
  have hM := entrySum_le fun j k => (hMb j k).1
  have hMi := entrySum_le fun j k => (hMb j k).2
  have hM' : (0 : ℝ) ≤ Fintype.card (ListIndex S) * (Fintype.card (ListIndex S) * B) :=
    (entrySum_nonneg M).trans hM
  unfold scalarBound
  gcongr
  all_goals repeat' (first
    | exact entrySum_nonneg _
    | exact hM'
    | exact Nat.cast_nonneg _
    | apply mul_nonneg
    | apply add_nonneg)

/-- The bound of `retracts_of_scalarChart`: `scalarBound` with the bound of
`exists_left_inverse` for the central matrix and the transpose of the selection. -/
def scalarConst (S : MarkedWires.Shape) (h d R : ℕ) (L : FI) (D : Type) [Fintype D]
    (B C eρ : ℝ) : ℝ :=
  scalarBound (Fintype.card (ListIndex S)) (Fintype.card (Param S h d R)) B
    (Fintype.card (ListIndex S) * (Fintype.card (L.α ⊕ Param S h d R) * max C 1)) eρ
    (Fintype.card (L.α ⊕ Param S h d R) * (Fintype.card (ListIndex S) *
      ((Fintype.card (L.α ⊕ Param S h d R)).factorial *
        max 1 (max C 1) ^ Fintype.card (L.α ⊕ Param S h d R))))
    (Fintype.card D * (Fintype.card (ListIndex S) * 1))

open Classical in
/-- `retracts_of_scalar` for a selection of scalar coordinates, read on the scalar list with the
induced flag. Apart from `B` and `ρ`, the bound depends only on the index types and on an entry
bound for the presentation. -/
theorem retracts_of_scalarChart (e : Presentation c L R) {F : Tape ℂ (ListIndex S)} {B : ℝ}
    (hB0 : 0 ≤ B) (hS : Simultaneous e false F B) (t : ℤ) {A : (Param S h d R → ℂ) → Prop}
    (image : ∀ q, e.image (F t) (Param.P q) (Param.D q) (Param.I q) (Param.c q) (Param.x q)
      (Param.n q) (Param.output q) ↔ A q)
    {keepI keepC keepX keepN : Bool} {Sq : (Param S h d R → ℂ) → Prop}
    (hSR : ∀ q, Sq q → Restricted .scalar keepI keepC keepX keepN q)
    {ρ : Matrix (Param S h d R) (Param S h d R) ℂ} {eρ : ℝ} (hρ : entrySum ρ ≤ eρ)
    (fix : ∀ q, Sq q → ρ *ᵥ q = q)
    (into : ∀ q, Restricted .scalar keepI keepC keepX keepN q → A q →
      Sq (ρ *ᵥ q) ∧ A (ρ *ᵥ q))
    {D : Type} [Fintype D] [DecidableEq D] {σ : D → S.shared.α} (hσ : Function.Injective σ)
    {C : ℝ} (hC : ∀ t k, |(e.matrix t k : ℝ)| ≤ C)
    (range : ∀ y, (∃ x, fromRows 0 ((select σ).map (Int.cast : ℤ → ℂ)) *ᵥ x = y) ↔
      ∃ q, Sq q ∧ y = e.vector 0 (Param.P q) (Param.D q) (Param.I q) (Param.c q) (Param.x q)
        (Param.n q) (Param.output q)) :
    Retracts ((select σ).map (Int.cast : ℤ → ℂ))
      (FlagInterpolation.pull (matInr S.extra.α S.shared.α ℂ) F t)
      (scalarConst S h d R L D B C eρ) := by
  unfold scalarConst
  obtain ⟨Lv, hLv, hLvb⟩ := exists_left_inverse (abs_centralMatrix_le e hC)
    (centralMatrix_injective e)
  set Gs := (select σ).map (Int.cast : ℤ → ℂ)
  have hLg : (fromRows (0 : Matrix S.extra.α D ℂ) Gs)ᵀ * fromRows (0 : Matrix S.extra.α D ℂ) Gs =
      1 := by
    rw [transpose_fromRows, fromCols_mul_fromRows, Matrix.transpose_zero, Matrix.zero_mul,
      zero_add]
    exact transpose_select_mul hσ
  have hLgb : ∀ j k, ‖(fromRows (0 : Matrix S.extra.α D ℂ) Gs)ᵀ j k‖ ≤ 1 := by
    intro j k
    rcases k with k | k
    · simp
    · simp only [Matrix.transpose_apply, fromRows_apply_inr, Gs, Matrix.map_apply, select]
      split_ifs <;> simp
  refine Retracts.inr ((retracts_of_scalar e hS t image hSR fix into hLg range hLv).mono
    (scalarBound_mono hB0 le_rfl (entrySum_nonneg _) ?_ (entrySum_nonneg _) hρ
      (entrySum_nonneg _) (entrySum_le hLvb) (entrySum_nonneg _) (entrySum_le hLgb)))
  refine entrySum_le fun i j => ?_
  rw [Matrix.map_apply, Complex.norm_intCast]
  exact abs_centralMatrix_le e hC i j

/-- The range of the chart `cx` on the long list: `C` and `X` free. -/
theorem cx_range (e : Presentation c L R) (y : ListIndex S → ℂ) :
    (∃ x, fromRows 0 ((select (cxLabels (S := S))).map (Int.cast : ℤ → ℂ)) *ᵥ x = y) ↔
      ∃ q : Param S h d R → ℂ, (Restricted .scalar false true true false q ∧
        Param.output q = 0) ∧ y = e.vector 0 (Param.P q) (Param.D q) (Param.I q) (Param.c q)
          (Param.x q) (Param.n q) (Param.output q) := by
  have hv (x : Unit ⊕ S.inputs.α → ℂ) :
      fromRows 0 ((select (cxLabels (S := S))).map (Int.cast : ℤ → ℂ)) *ᵥ x =
        e.vector 0 0 0 0 (x (.inl ())) (fun i => x (.inr i)) 0 0 := by
    rw [vector_scalar, fromRows_mulVec, Matrix.zero_mulVec, mulVec_intCast]
    funext k
    rcases k with k | (⟨⟩ | i | i | o)
    · rfl
    · exact mv_select cxLabels_injective x (.inl ())
    · exact mv_select cxLabels_injective x (.inr i)
    · exact mv_select_off x _ (by rintro (_ | _) h <;> cases h)
    · exact mv_select_off x _ (by rintro (_ | _) h <;> cases h)
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Param.mk 0 0 0 (x (.inl ())) (fun i => x (.inr i)) 0 0,
      ⟨⟨⟨rfl, rfl, rfl⟩, fun _ => rfl, fun h => Bool.noConfusion h,
        fun h => Bool.noConfusion h, fun _ => rfl⟩, rfl⟩, hv x⟩
  · rintro ⟨q, ⟨⟨⟨hP, hD, hI⟩, -, -, -, hN⟩, hO⟩, rfl⟩
    refine ⟨Sum.elim (fun _ => Param.c q) (Param.x q), ?_⟩
    rw [hv, hP, hD, hI, hN rfl, hO]
    rfl

/-- The range of the chart `c` on the long list: only `C`. -/
theorem c_range (e : Presentation c L R) (y : ListIndex S → ℂ) :
    (∃ x, fromRows 0 ((select (cLabels (S := S))).map (Int.cast : ℤ → ℂ)) *ᵥ x = y) ↔
      ∃ q : Param S h d R → ℂ, (Restricted .scalar false true false false q ∧
        Param.output q = 0) ∧ y = e.vector 0 (Param.P q) (Param.D q) (Param.I q) (Param.c q)
          (Param.x q) (Param.n q) (Param.output q) := by
  have hv (x : Unit → ℂ) :
      fromRows 0 ((select (cLabels (S := S))).map (Int.cast : ℤ → ℂ)) *ᵥ x =
        e.vector 0 0 0 0 (x ()) 0 0 0 := by
    rw [vector_scalar, fromRows_mulVec, Matrix.zero_mulVec, mulVec_intCast]
    funext k
    rcases k with k | (⟨⟩ | i | i | o)
    · rfl
    · exact mv_select cLabels_injective x ()
    · exact mv_select_off x _ (by rintro _ h; cases h)
    · exact mv_select_off x _ (by rintro _ h; cases h)
    · exact mv_select_off x _ (by rintro _ h; cases h)
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Param.mk 0 0 0 (x ()) 0 0 0,
      ⟨⟨⟨rfl, rfl, rfl⟩, fun _ => rfl, fun h => Bool.noConfusion h, fun _ => rfl,
        fun _ => rfl⟩, rfl⟩, hv x⟩
  · rintro ⟨q, ⟨⟨⟨hP, hD, hI⟩, -, -, hX, hN⟩, hO⟩, rfl⟩
    refine ⟨fun _ => Param.c q, ?_⟩
    rw [hv, hP, hD, hI, hX rfl, hN rfl, hO]

section Rows

variable {H : Ranks.Hodge h d R} {A : HodgeData S H} {b : Location A false} {E : Extension b}
  {f : Display S} {energy : ℝ} {m : L.α → ℝ}

/-- The row `CX` on the active flag of the scalar list, from a retraction `ρ` of its parameters
onto zero output. -/
theorem retracts_cx_active (e : Presentation c L R) (g : CentralFlags e E f energy m) (t : ℤ)
    {ρ : Matrix (Param S h d R) (Param S h d R) ℂ} {eρ : ℝ} (hρ : entrySum ρ ≤ eρ)
    (fix : ∀ q, Restricted .scalar false true true false q → Param.output q = 0 →
      ρ *ᵥ q = q)
    (into : ∀ q, Restricted .scalar false true true false q → E.activeAt t q →
      Restricted .scalar false true true false (ρ *ᵥ q) ∧ Param.output (ρ *ᵥ q) = 0 ∧
        E.activeAt t (ρ *ᵥ q))
    {C : ℝ} (hC : ∀ t k, |(e.matrix t k : ℝ)| ≤ C) :
    Retracts ((select (cxLabels (S := S))).map (Int.cast : ℤ → ℂ))
      (FlagInterpolation.pull (matInr S.extra.α S.shared.α ℂ) f.active t)
      (scalarConst S h d R L (Unit ⊕ S.inputs.α) f.activeBound C eρ) :=
  retracts_of_scalarChart e g.activeFrame.bound_nonneg g.activeFrame t
    (fun _ => g.active t _ _ _ _ _ _ _) (fun _ h => h.1) hρ (fun q h => fix q h.1 h.2)
    (fun q hq ha => ⟨⟨(into q hq ha).1, (into q hq ha).2.1⟩, (into q hq ha).2.2⟩)
    cxLabels_injective hC (cx_range e)

/-- The row `CX` on the dormant flag of the scalar list, by the zero-output projection. -/
theorem retracts_cx_dormant (e : Presentation c L R) (g : CentralFlags e E f energy m) (t : ℤ)
    {C : ℝ} (hC : ∀ t k, |(e.matrix t k : ℝ)| ≤ C) :
    Retracts ((select (cxLabels (S := S))).map (Int.cast : ℤ → ℂ))
      (FlagInterpolation.pull (matInr S.extra.α S.shared.α ℂ) f.dormant t)
      (scalarConst S h d R L (Unit ⊕ S.inputs.α) f.dormantBound C
        (Fintype.card (Param S h d R) * (Fintype.card (Param S h d R) * 2))) :=
  retracts_of_scalarChart e g.dormantFrame.bound_nonneg g.dormantFrame t
    (fun _ => g.dormant t _ _ _ _ _ _ _) (fun _ h => h.1) entrySum_zeroOutput_le
    (fun _ h => zeroOutput_fix h.2)
    (fun q hq ha => ⟨⟨hq.zeroOutput, output_zeroOutput q⟩, E.dormant_zeroOutput ha⟩)
    cxLabels_injective hC (cx_range e)

/-- The row `C` on the active flag of the scalar list, from a retraction `ρ` of its parameters
onto zero output. -/
theorem retracts_c_active (e : Presentation c L R) (g : CentralFlags e E f energy m) (t : ℤ)
    {ρ : Matrix (Param S h d R) (Param S h d R) ℂ} {eρ : ℝ} (hρ : entrySum ρ ≤ eρ)
    (fix : ∀ q, Restricted .scalar false true false false q → Param.output q = 0 →
      ρ *ᵥ q = q)
    (into : ∀ q, Restricted .scalar false true false false q → E.activeAt t q →
      Restricted .scalar false true false false (ρ *ᵥ q) ∧ Param.output (ρ *ᵥ q) = 0 ∧
        E.activeAt t (ρ *ᵥ q))
    {C : ℝ} (hC : ∀ t k, |(e.matrix t k : ℝ)| ≤ C) :
    Retracts ((select (cLabels (S := S))).map (Int.cast : ℤ → ℂ))
      (FlagInterpolation.pull (matInr S.extra.α S.shared.α ℂ) f.active t)
      (scalarConst S h d R L Unit f.activeBound C eρ) :=
  retracts_of_scalarChart e g.activeFrame.bound_nonneg g.activeFrame t
    (fun _ => g.active t _ _ _ _ _ _ _) (fun _ h => h.1) hρ (fun q h => fix q h.1 h.2)
    (fun q hq ha => ⟨⟨(into q hq ha).1, (into q hq ha).2.1⟩, (into q hq ha).2.2⟩)
    cLabels_injective hC (c_range e)

/-- The row `C` on the dormant flag of the scalar list, by the zero-output projection. -/
theorem retracts_c_dormant (e : Presentation c L R) (g : CentralFlags e E f energy m) (t : ℤ)
    {C : ℝ} (hC : ∀ t k, |(e.matrix t k : ℝ)| ≤ C) :
    Retracts ((select (cLabels (S := S))).map (Int.cast : ℤ → ℂ))
      (FlagInterpolation.pull (matInr S.extra.α S.shared.α ℂ) f.dormant t)
      (scalarConst S h d R L Unit f.dormantBound C
        (Fintype.card (Param S h d R) * (Fintype.card (Param S h d R) * 2))) :=
  retracts_of_scalarChart e g.dormantFrame.bound_nonneg g.dormantFrame t
    (fun _ => g.dormant t _ _ _ _ _ _ _) (fun _ h => h.1) entrySum_zeroOutput_le
    (fun _ h => zeroOutput_fix h.2)
    (fun q hq ha => ⟨⟨hq.zeroOutput, output_zeroOutput q⟩, E.dormant_zeroOutput ha⟩)
    cLabels_injective hC (c_range e)

end Rows

end Row

end
end SectionConjecture.LogBound.JointPlan.Centres
