import SectionConjecture.LogBound.JointPlan.Centres.Slot
import SectionConjecture.LogBound.JointPlan.Centres.StepRetraction
import SectionConjecture.LogBound.JointPlan.Centres.Outputs
import SectionConjecture.LogBound.JointPlan.Centres.Charts

/-!
# Step retractions of the presented row charts

Lemma 17.1 (`lem:table`), `blueprint/Proof-RankTable.md`, "A section on the output image" and
"Integral charts of the ten restrictions". `Input.of_star` asks for step retractions
(`Retracts`) of each upper row chart on both flags at every level, with entry bounds. This file
gives them for the presented upper rows at one position: `I` (`equations`, `lastChart`), `P_c`
(`pc`, `pcChart`) and the top row (`topChart`):

* `centralMatrix` presents the central vectors `Presentation.vector` with the kernel coordinates
  and all parameters free; the simultaneous frame of `CentralFlags` is a frame for its image.
* `retracts_of_simultaneous` builds the retraction of a chart from a simultaneous frame, a
  bounded retraction `ρ` of the parameters onto the row, and left inverses of the chart and of
  `centralMatrix` (`exists_step_retraction`).
* `retracts_of_chart` specializes this to a row chart whose range is the image of the row's
  parameters, with the constant `rowConst`.
* The active rows take the retraction `ρ` onto zero output as a hypothesis (it comes from the
  section `j` of the blueprint); the dormant rows use `zeroOutput`, which is permitted because
  the dormant conditions allow pure output; the top row keeps its output free and uses `ρ = 1`.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups FlagInterpolation
open Matrix

section Central

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
  {c : MarkedWires.Central S K h d}

/-- The kernel coordinates followed by the parameters of the central quotient, as the columns
of the presented central vectors. -/
def paramEquiv : L.α ⊕ Param S h d R ≃ (Source L h d R ⊕ S.equations.α) ⊕ S.shared.α where
  toFun
    | .inl l => .inl (.inl (.inl l))
    | .inr (.inl μ) => .inl (.inl (.inr (.inl μ)))
    | .inr (.inr (.inl z)) => .inl (.inl (.inr (.inr z)))
    | .inr (.inr (.inr (.inl j))) => .inl (.inr j)
    | .inr (.inr (.inr (.inr u))) => .inr u
  invFun
    | .inl (.inl (.inl l)) => .inl l
    | .inl (.inl (.inr (.inl μ))) => .inr (.inl μ)
    | .inl (.inl (.inr (.inr z))) => .inr (.inr (.inl z))
    | .inl (.inr j) => .inr (.inr (.inr (.inl j)))
    | .inr u => .inr (.inr (.inr (.inr u)))
  left_inv := by rintro (l | μ | z | j | u) <;> rfl
  right_inv := by rintro (((l | μ | z) | j) | u) <;> rfl

theorem mv_select_id {T M : Type} [DecidableEq T] [Fintype T] [AddCommGroup M] (x : T → M) :
    mv (R := ℤ) (select (id : T → T)) x = x :=
  funext fun j => mv_select Function.injective_id x j

/-- The central vectors as one integral matrix in the kernel coordinates and the parameters. -/
def centralMatrix (e : Presentation c L R) : Matrix (ListIndex S) (L.α ⊕ Param S h d R) ℤ :=
  (presentMatrix e (select id) (select id) (select id)).submatrix id paramEquiv

theorem centralMatrix_mulVec (e : Presentation c L R) (z : L.α → ℂ) (q : Param S h d R → ℂ) :
    (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z q =
      e.vector z (Param.P q) (Param.D q) (Param.I q) (Param.c q) (Param.x q) (Param.n q)
        (Param.output q) := by
  unfold centralMatrix
  rw [← Matrix.submatrix_map, Matrix.submatrix_mulVec_equiv, mulVec_intCast, mv_presentMatrix,
    vector_eq, mv_select_id, mv_select_id, mv_select_id]
  funext t
  rcases t with (t | t) | t
  · change mv e.matrix _ t = mv e.matrix _ t
    congr 2
    funext s
    rcases s with l | μ | z <;> rfl
  · rfl
  · rcases t with _ | j | j | o <;> rfl

theorem centralMatrix_injective (e : Presentation c L R) :
    Function.Injective ((centralMatrix e).map (Int.cast : ℤ → ℂ)).mulVec := by
  intro v w hvw
  unfold centralMatrix at hvw
  rw [← Matrix.submatrix_map, Matrix.submatrix_mulVec_equiv, Matrix.submatrix_mulVec_equiv] at hvw
  have h := presentMatrix_injective e (mv_select_injective Function.injective_id)
    (mv_select_injective Function.injective_id) (mv_select_injective Function.injective_id) hvw
  funext j
  simpa using congrFun h (paramEquiv j)

theorem mul_select_id {m T : Type} [Fintype T] [DecidableEq T] (A : Matrix m T ℤ) :
    A * select (id : T → T) = A := by
  ext i j
  simp [Matrix.mul_apply, select]

/-- The entries of the central matrix are those of the presentation, zero or one. -/
theorem abs_centralMatrix_le (e : Presentation c L R) {C : ℝ}
    (hC : ∀ t k, |(e.matrix t k : ℝ)| ≤ C) (t : ListIndex S) (j : L.α ⊕ Param S h d R) :
    |(centralMatrix e t j : ℝ)| ≤ max C 1 := by
  unfold centralMatrix
  simp only [Matrix.submatrix_apply, id]
  generalize paramEquiv j = k
  have h0 : (0 : ℝ) ≤ max C 1 := zero_le_one.trans (le_max_right _ _)
  have hs : ∀ {T : Type} [DecidableEq T] (a b : T), |(select (id : T → T) a b : ℝ)| ≤ max C 1 :=
    fun a b => (abs_select_le _ a b).trans (le_max_right _ _)
  set P := presentMatrix e (select (id : Source L h d R → Source L h d R))
    (select (id : S.equations.α → S.equations.α)) (select (id : S.shared.α → S.shared.α))
  rcases t with (t | t) | t <;> rcases k with (k | k) | k
  · have : P (.inl (.inl t)) (.inl (.inl k)) = e.matrix t k :=
      congrFun (congrFun (mul_select_id e.matrix) t) k
    rw [this]
    exact (hC t k).trans (le_max_left _ _)
  · have : P (.inl (.inl t)) (.inl (.inr k)) = 0 := rfl
    simp [this, h0]
  · have : P (.inl (.inl t)) (.inr k) = 0 := rfl
    simp [this, h0]
  · have : P (.inl (.inr t)) (.inl (.inl k)) = 0 := rfl
    simp [this, h0]
  · exact hs t k
  · have : P (.inl (.inr t)) (.inr k) = 0 := rfl
    simp [this, h0]
  · have : P (.inr t) (.inl (.inl k)) = 0 := rfl
    simp [this, h0]
  · have : P (.inr t) (.inl (.inr k)) = 0 := rfl
    simp [this, h0]
  · exact hs t k

end Central

section Row

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
  {c : MarkedWires.Central S K h d}

/-- A preliminary restriction other than the scalar one, in the kernel coordinates and the
parameters. -/
theorem preliminary_eq (e : Presentation c L R) {mode : Preliminary} (hmode : mode ≠ .scalar)
    (keepI keepC keepX keepN : Bool) :
    e.preliminary mode keepI keepC keepX keepN =
      {y | ∃ z q, Restricted mode keepI keepC keepX keepN q ∧
        y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z q} := by
  ext y
  simp only [Set.mem_ofPred_eq, centralMatrix_mulVec]
  constructor
  · rintro ⟨z, P, D, I, c', x, n, o, rfl, hm, hI, hC, hX, hN⟩
    refine ⟨z, Param.mk P D I c' x n o, ⟨?_, hI, hC, hX, hN⟩, rfl⟩
    cases mode
    · trivial
    · exact hm
    · exact hm
    · exact absurd rfl hmode
  · rintro ⟨z, q, ⟨hm, hI, hC, hX, hN⟩, rfl⟩
    refine ⟨z, _, _, _, _, _, _, _, rfl, ?_, hI, hC, hX, hN⟩
    cases mode
    · trivial
    · exact hm
    · exact hm
    · exact absurd rfl hmode

/-- The polynomial in the bounds of `exists_step_retraction`, with one bound `B` on the entries
of the adapted basis and its inverse. -/
def rowBound (nT nQ : ℕ) (B eV eρ eL eG : ℝ) : ℝ :=
  eG * ((nT + (nT + (nT * (nT * B)) * nT * (nT * (nT * B))) * (eV * (nQ + eρ) * eL)) *
    ((nT * (nT * B)) * nT * (nT * (nT * B))))

open Classical in
/-- Lemma 17.1, one upper row at one level of one flag: a step retraction of the chart from the
simultaneous frame of the flag, the parametrization of the central vectors and a retraction `ρ`
of the parameters onto the row. -/
theorem retracts_of_simultaneous (e : Presentation c L R) {F : Tape ℂ (ListIndex S)} {B : ℝ}
    (hS : Simultaneous e false F B) (t : ℤ) {A : (Param S h d R → ℂ) → Prop}
    (image : ∀ q, e.image (F t) (Param.P q) (Param.D q) (Param.I q) (Param.c q) (Param.x q)
      (Param.n q) (Param.output q) ↔ A q)
    {mode : Preliminary} (hmode : mode ≠ .scalar) {keepI keepC keepX keepN : Bool}
    {Sq : (Param S h d R → ℂ) → Prop}
    (hSR : ∀ q, Sq q → Restricted mode keepI keepC keepX keepN q)
    {ρ : Matrix (Param S h d R) (Param S h d R) ℂ} (fix : ∀ q, Sq q → ρ *ᵥ q = q)
    (into : ∀ q, Restricted mode keepI keepC keepX keepN q → A q → Sq (ρ *ᵥ q) ∧ A (ρ *ᵥ q))
    {D : Type} [Fintype D] [DecidableEq D] {G : Matrix (ListIndex S) D ℂ}
    {Lg : Matrix D (ListIndex S) ℂ} (hLg : Lg * G = 1)
    (range : ∀ y, (∃ x, G *ᵥ x = y) ↔ ∃ z q, Sq q ∧ y = e.vector z (Param.P q) (Param.D q)
      (Param.I q) (Param.c q) (Param.x q) (Param.n q) (Param.output q))
    {Lv : Matrix (L.α ⊕ Param S h d R) (ListIndex S) ℂ}
    (hLv : Lv * (centralMatrix e).map (Int.cast : ℤ → ℂ) = 1) :
    Retracts G (F t) (rowBound (Fintype.card (ListIndex S)) (Fintype.card (Param S h d R)) B
      (entrySum ((centralMatrix e).map (Int.cast : ℤ → ℂ))) (entrySum ρ) (entrySum Lv)
      (entrySum Lg)) := by
  obtain ⟨dd, M, hshow, hMb, hZ, hpre⟩ := hS
  have hH := hpre rfl mode keepI keepC keepX keepN
  rw [preliminary_eq e hmode] at hH
  have hZ' : Adapted M (Set.range fun z =>
      (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z (0 : Param S h d R → ℂ)) := by
    simp_rw [centralMatrix_mulVec]
    exact hZ
  obtain ⟨r, hrG, hrF, hrb⟩ := exists_step_retraction hshow.unit hLv hSR hZ' hH
    (Shows.adapted hshow t) (fun q => by simp_rw [centralMatrix_mulVec]; exact image q) fix into hLg
    (fun y => by simp_rw [centralMatrix_mulVec]; exact range y)
  refine ⟨r, hrG, hrF, fun a b => (norm_le_entrySum r a b).trans (hrb.trans ?_)⟩
  have hM := entrySum_le fun j k => (hMb j k).1
  have hMi := entrySum_le fun j k => (hMb j k).2
  have hM' : (0 : ℝ) ≤ Fintype.card (ListIndex S) * (Fintype.card (ListIndex S) * B) :=
    (entrySum_nonneg M).trans hM
  unfold rowBound
  gcongr
  all_goals repeat' (first
    | exact entrySum_nonneg _
    | exact hM'
    | exact Nat.cast_nonneg _
    | apply mul_nonneg
    | apply add_nonneg)

theorem Retracts.mono {T D : Type} [Fintype T] [Fintype D] [DecidableEq D] {G : Matrix T D ℂ}
    {F : Submodule ℂ (T → ℂ)} {b b' : ℝ} (h : Retracts G F b) (hb : b ≤ b') :
    Retracts G F b' := by
  obtain ⟨r, h₁, h₂, h₃⟩ := h
  exact ⟨r, h₁, h₂, fun a c => (h₃ a c).trans hb⟩

theorem rowBound_mono {nT nQ : ℕ} {B B' eV eV' eρ eρ' eL eL' eG eG' : ℝ}
    (hB0 : 0 ≤ B) (hB : B ≤ B') (hV0 : 0 ≤ eV) (hV : eV ≤ eV') (hρ0 : 0 ≤ eρ) (hρ : eρ ≤ eρ')
    (hL0 : 0 ≤ eL) (hL : eL ≤ eL') (hG0 : 0 ≤ eG) (hG : eG ≤ eG') :
    rowBound nT nQ B eV eρ eL eG ≤ rowBound nT nQ B' eV' eρ' eL' eG' := by
  have := hB0.trans hB
  have := hV0.trans hV
  have := hρ0.trans hρ
  have := hL0.trans hL
  have := hG0.trans hG
  unfold rowBound
  gcongr ?_ * ((_ + (_ + (_ * (_ * ?_)) * _ * (_ * (_ * ?_))) * (?_ * (_ + ?_) * ?_)) *
    ((_ * (_ * ?_)) * _ * (_ * (_ * ?_))))

open Classical in
/-- The zero-output projection `q ↦ q - pure (output q)` of the parameters. -/
def zeroOutput (S : MarkedWires.Shape) (h d R : ℕ) :
    Matrix (Param S h d R) (Param S h d R) ℂ :=
  LinearMap.toMatrix' (LinearMap.id - Param.pure ∘ₗ Param.outputL)

open Classical in
theorem zeroOutput_mulVec (q : Param S h d R → ℂ) :
    zeroOutput S h d R *ᵥ q = q - Param.pure (Param.output q) := by
  rw [zeroOutput, LinearMap.toMatrix'_mulVec]
  rfl

open Classical in
theorem norm_zeroOutput_le (j k : Param S h d R) : ‖zeroOutput S h d R j k‖ ≤ 2 := by
  rw [zeroOutput, LinearMap.toMatrix'_apply]
  have he : ‖(Pi.single k 1 : Param S h d R → ℂ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j' => ?_
    by_cases hj : j' = k
    · subst hj
      simp
    · simp [Pi.single_eq_of_ne hj]
  change ‖(Pi.single k 1 : Param S h d R → ℂ) j -
    Param.pure (Param.output (Pi.single k 1 : Param S h d R → ℂ)) j‖ ≤ 2
  refine (norm_sub_le _ _).trans ?_
  have h₁ := (norm_le_pi_norm (Pi.single k 1 : Param S h d R → ℂ) j).trans he
  have h₂ := (norm_le_pi_norm (Param.pure (S := S) (h := h) (d := d) (R := R)
    (Param.output (Pi.single k 1 : Param S h d R → ℂ))) j).trans
      ((Param.norm_pure_le _).trans ((Param.norm_output_le _).trans he))
  linarith

theorem entrySum_zeroOutput_le :
    entrySum (zeroOutput S h d R) ≤
      Fintype.card (Param S h d R) * (Fintype.card (Param S h d R) * 2) :=
  entrySum_le norm_zeroOutput_le

theorem zeroOutput_fix {q : Param S h d R → ℂ} (hq : Param.output q = 0) :
    zeroOutput S h d R *ᵥ q = q := by
  rw [zeroOutput_mulVec, hq, map_zero, sub_zero]

theorem output_zeroOutput (q : Param S h d R → ℂ) :
    Param.output (zeroOutput S h d R *ᵥ q) = 0 := by
  rw [zeroOutput_mulVec, Param.output_sub, Param.output_pure, sub_self]

theorem Restricted.zeroOutput {mode : Preliminary} {keepI keepC keepX keepN : Bool}
    {q : Param S h d R → ℂ} (hq : Restricted mode keepI keepC keepX keepN q) :
    Restricted mode keepI keepC keepX keepN (zeroOutput S h d R *ᵥ q) := by
  rw [zeroOutput_mulVec]
  exact hq.sub (Restricted.pure _ _ _ _ _ _)

/-- The dormant flag involves the output only through `outputStep`, so the zero-output
projection preserves it. -/
theorem Extension.dormant_zeroOutput {H : Ranks.Hodge h d R} {A : HodgeData S H} {arc : Bool}
    {b : Location A arc} (E : Extension b) {r : ℤ} {q : Param S h d R → ℂ}
    (hq : E.dormant r (Param.P q) (Param.D q) (Param.I q) (Param.c q) (Param.x q) (Param.n q)
      (Param.output q)) :
    E.dormant r (Param.P (zeroOutput S h d R *ᵥ q)) (Param.D (zeroOutput S h d R *ᵥ q))
      (Param.I (zeroOutput S h d R *ᵥ q)) (Param.c (zeroOutput S h d R *ᵥ q))
      (Param.x (zeroOutput S h d R *ᵥ q)) (Param.n (zeroOutput S h d R *ᵥ q))
      (Param.output (zeroOutput S h d R *ᵥ q)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hq
  have ho : Param.output (zeroOutput S h d R *ᵥ q) = Param.output q - Param.output q := by
    rw [output_zeroOutput, sub_self]
  rw [ho]
  simp only [zeroOutput_mulVec, Param.P_sub, Param.P_pure, Param.D_sub, Param.D_pure,
    Param.I_sub, Param.I_pure, Param.c_sub, Param.c_pure, Param.x_sub, Param.x_pure,
    Param.n_sub, Param.n_pure, sub_zero]
  exact ⟨h₁, h₂, h₃, E.outputStep_sub h₄ h₄⟩

/-- The bound of `retracts_of_chart`: `rowBound` with the bounds of `exists_left_inverse` for
the central matrix and for a chart with columns `D`, from entry bounds `C` and `Cz`. -/
def rowConst (S : MarkedWires.Shape) (h d R : ℕ) (L : FI) (D : Type) [Fintype D]
    (B C Cz eρ : ℝ) : ℝ :=
  rowBound (Fintype.card (ListIndex S)) (Fintype.card (Param S h d R)) B
    (Fintype.card (ListIndex S) * (Fintype.card (L.α ⊕ Param S h d R) * max C 1)) eρ
    (Fintype.card (L.α ⊕ Param S h d R) * (Fintype.card (ListIndex S) *
      ((Fintype.card (L.α ⊕ Param S h d R)).factorial *
        max 1 (max C 1) ^ Fintype.card (L.α ⊕ Param S h d R))))
    (Fintype.card D * (Fintype.card (ListIndex S) *
      ((Fintype.card D).factorial * max 1 Cz ^ Fintype.card D)))

open Classical in
/-- `retracts_of_simultaneous` for an integral chart of the row, with left inverses of the
chart and of the central matrix from `exists_left_inverse`. Apart from `B` and `ρ`, the bound
depends only on the index types and on entry bounds for the presentation and the chart. -/
theorem retracts_of_chart (e : Presentation c L R) {F : Tape ℂ (ListIndex S)} {B : ℝ}
    (hB0 : 0 ≤ B) (hS : Simultaneous e false F B) (t : ℤ) {A : (Param S h d R → ℂ) → Prop}
    (image : ∀ q, e.image (F t) (Param.P q) (Param.D q) (Param.I q) (Param.c q) (Param.x q)
      (Param.n q) (Param.output q) ↔ A q)
    {mode : Preliminary} (hmode : mode ≠ .scalar) {keepI keepC keepX keepN : Bool}
    {Sq : (Param S h d R → ℂ) → Prop}
    (hSR : ∀ q, Sq q → Restricted mode keepI keepC keepX keepN q)
    {ρ : Matrix (Param S h d R) (Param S h d R) ℂ} {eρ : ℝ} (hρ : entrySum ρ ≤ eρ)
    (fix : ∀ q, Sq q → ρ *ᵥ q = q)
    (into : ∀ q, Restricted mode keepI keepC keepX keepN q → A q → Sq (ρ *ᵥ q) ∧ A (ρ *ᵥ q))
    {D : Type} [Fintype D] [DecidableEq D] {Fz : Matrix (ListIndex S) D ℤ} {C Cz : ℝ}
    (hC : ∀ t k, |(e.matrix t k : ℝ)| ≤ C) (hFz : ∀ i j, |(Fz i j : ℝ)| ≤ Cz)
    (hinj : Function.Injective (Fz.map (Int.cast : ℤ → ℂ)).mulVec)
    (range : ∀ y, (∃ x, Fz.map (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔ ∃ z q, Sq q ∧
      y = e.vector z (Param.P q) (Param.D q) (Param.I q) (Param.c q) (Param.x q) (Param.n q)
        (Param.output q)) :
    Retracts (Fz.map (Int.cast : ℤ → ℂ)) (F t) (rowConst S h d R L D B C Cz eρ) := by
  unfold rowConst
  obtain ⟨Lv, hLv, hLvb⟩ := exists_left_inverse (abs_centralMatrix_le e hC)
    (centralMatrix_injective e)
  obtain ⟨Lg, hLg, hLgb⟩ := exists_left_inverse hFz hinj
  refine (retracts_of_simultaneous e hS t image hmode hSR fix into hLg range hLv).mono
    (rowBound_mono hB0 le_rfl (entrySum_nonneg _) ?_ (entrySum_nonneg _) hρ (entrySum_nonneg _)
      (entrySum_le hLvb) (entrySum_nonneg _) (entrySum_le hLgb))
  refine entrySum_le fun i j => ?_
  rw [Matrix.map_apply, Complex.norm_intCast]
  exact abs_centralMatrix_le e hC i j

/-- The bound on the entries of a presented chart in `presentMatrix_bound`. -/
def presentBound (L : FI) (h d R : ℕ) (C : ℝ) : ℝ :=
  1 + Fintype.card (Source L h d R) * (C * (Fintype.card (Source L h d R) * ((1 + C) * 1)))

/-- The bound of a simultaneous frame is nonnegative: the scalar list is never empty. -/
theorem Simultaneous.bound_nonneg {e : Presentation c L R} {arc : Bool}
    {F : Tape ℂ (ListIndex S)} {B : ℝ} (hS : Simultaneous e arc F B) : 0 ≤ B := by
  obtain ⟨-, M, -, hMb, -⟩ := hS
  let x : ListIndex S := .inr (.inl ())
  exact (norm_nonneg _).trans (hMb x x).1

theorem last_range' (e : Presentation c L R) (σ : Request h d ⊕ Coeff h d R → L.α → ℤ)
    (y : ListIndex S → ℂ) :
    (∃ x, (presentMatrix e (shift σ * select (lastLabels (L := L) (h := h) (d := d) (R := R)))
      (select id) (select (Empty.elim : Empty → S.shared.α))).map (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔
      ∃ z q, (Restricted .zero true false false false q ∧ Param.output q = 0) ∧
        y = e.vector z (Param.P q) (Param.D q) (Param.I q) (Param.c q) (Param.x q) (Param.n q)
          (Param.output q) := by
  rw [last_range]
  constructor
  · rintro ⟨z, D, I, rfl⟩
    exact ⟨z, Param.mk 0 D I 0 0 0 0, ⟨⟨rfl, fun h => absurd h (by decide), fun _ => rfl,
      fun _ => rfl, fun _ => rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨z, q, ⟨⟨hP, -, hc, hx, hn⟩, ho⟩, rfl⟩
    refine ⟨z, Param.D q, Param.I q, ?_⟩
    rw [show Param.P q = 0 from hP, hc rfl, hx rfl, hn rfl, ho]

theorem pc_range' (e : Presentation c L R) (σ : Request h d ⊕ Coeff h d R → L.α → ℤ)
    (y : ListIndex S → ℂ) :
    (∃ x, (presentMatrix e (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
      (select (Empty.elim : Empty → S.equations.α))
      (select (Empty.elim : Empty → S.shared.α))).map (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔
      ∃ z q, (Restricted .constant false false false false q ∧ Param.output q = 0) ∧
        y = e.vector z (Param.P q) (Param.D q) (Param.I q) (Param.c q) (Param.x q) (Param.n q)
          (Param.output q) := by
  rw [pc_range]
  constructor
  · rintro ⟨z, t, D, rfl⟩
    exact ⟨z, Param.mk (Pi.single (DigitBlocks.origin h d) t) D 0 0 0 0 0,
      ⟨⟨⟨t, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨z, q, ⟨⟨⟨t, hP⟩, hI, hc, hx, hn⟩, ho⟩, rfl⟩
    refine ⟨z, t, Param.D q, ?_⟩
    rw [hP, hI rfl, hc rfl, hx rfl, hn rfl, ho]

theorem top_range' (e : Presentation c L R) (σ : Request h d ⊕ Coeff h d R → L.α → ℤ)
    (y : ListIndex S → ℂ) :
    (∃ x, (presentMatrix e (shift σ * select (id : Source L h d R → Source L h d R))
      (select id) (select id)).map (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔
      ∃ z q, Restricted .full true true true true q ∧
        y = e.vector z (Param.P q) (Param.D q) (Param.I q) (Param.c q) (Param.x q) (Param.n q)
          (Param.output q) := by
  rw [top_range]
  constructor
  · rintro ⟨z, P, D, I, C, X, N, O, rfl⟩
    exact ⟨z, Param.mk P D I C X N O, ⟨trivial, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, rfl⟩
  · rintro ⟨z, q, -, rfl⟩
    exact ⟨z, _, _, _, _, _, _, _, rfl⟩

section Rows

variable {H : Ranks.Hodge h d R} {A : HodgeData S H} {b : Location A false} {E : Extension b}
  {f : Display S} {energy : ℝ} {m : L.α → ℝ}

/-- The equations row `U (s+1)` on the active flag, from a retraction `ρ` of its parameters
onto zero output. -/
theorem retracts_last_active (e : Presentation c L R)
    (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) (g : CentralFlags e E f energy m) (t : ℤ)
    {ρ : Matrix (Param S h d R) (Param S h d R) ℂ} {eρ : ℝ} (hρ : entrySum ρ ≤ eρ)
    (fix : ∀ q, Restricted .zero true false false false q → Param.output q = 0 → ρ *ᵥ q = q)
    (into : ∀ q, Restricted .zero true false false false q → E.activeAt t q →
      Restricted .zero true false false false (ρ *ᵥ q) ∧ Param.output (ρ *ᵥ q) = 0 ∧
        E.activeAt t (ρ *ᵥ q))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t k, |(e.matrix t k : ℝ)| ≤ C)
    (hσ : ∀ b l, |(σ b l : ℝ)| ≤ C) :
    Retracts ((presentMatrix e
      (shift σ * select (lastLabels (L := L) (h := h) (d := d) (R := R))) (select id)
      (select (Empty.elim : Empty → S.shared.α))).map (Int.cast : ℤ → ℂ)) (f.active t)
      (rowConst S h d R L (((L.α ⊕ Coeff h d R) ⊕ S.equations.α) ⊕ Empty) f.activeBound C
        (presentBound L h d R C) eρ) :=
  retracts_of_chart e g.activeFrame.bound_nonneg g.activeFrame t
    (fun _ => g.active t _ _ _ _ _ _ _) (fun h => Preliminary.noConfusion h) (fun _ h => h.1)
    hρ (fun q h => fix q h.1 h.2)
    (fun q hq ha => ⟨⟨(into q hq ha).1, (into q hq ha).2.1⟩, (into q hq ha).2.2⟩) hC
    (presentMatrix_bound e σ _ (abs_select_le _) (abs_select_le _) hC0 hC hσ)
    (last_injective e σ) (last_range' e σ)

/-- The equations row on the dormant flag, by the zero-output projection. -/
theorem retracts_last_dormant (e : Presentation c L R)
    (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) (g : CentralFlags e E f energy m) (t : ℤ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t k, |(e.matrix t k : ℝ)| ≤ C)
    (hσ : ∀ b l, |(σ b l : ℝ)| ≤ C) :
    Retracts ((presentMatrix e
      (shift σ * select (lastLabels (L := L) (h := h) (d := d) (R := R))) (select id)
      (select (Empty.elim : Empty → S.shared.α))).map (Int.cast : ℤ → ℂ)) (f.dormant t)
      (rowConst S h d R L (((L.α ⊕ Coeff h d R) ⊕ S.equations.α) ⊕ Empty) f.dormantBound C
        (presentBound L h d R C)
        (Fintype.card (Param S h d R) * (Fintype.card (Param S h d R) * 2))) :=
  retracts_of_chart e g.dormantFrame.bound_nonneg g.dormantFrame t
    (fun _ => g.dormant t _ _ _ _ _ _ _) (fun h => Preliminary.noConfusion h) (fun _ h => h.1)
    entrySum_zeroOutput_le (fun _ h => zeroOutput_fix h.2)
    (fun q hq ha => ⟨⟨hq.zeroOutput, output_zeroOutput q⟩, E.dormant_zeroOutput ha⟩) hC
    (presentMatrix_bound e σ _ (abs_select_le _) (abs_select_le _) hC0 hC hσ)
    (last_injective e σ) (last_range' e σ)

/-- The row `pc` on the active flag, from a retraction `ρ` of its parameters onto
zero output. -/
theorem retracts_pc_active (e : Presentation c L R)
    (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) (g : CentralFlags e E f energy m) (t : ℤ)
    {ρ : Matrix (Param S h d R) (Param S h d R) ℂ} {eρ : ℝ} (hρ : entrySum ρ ≤ eρ)
    (fix : ∀ q, Restricted .constant false false false false q → Param.output q = 0 →
      ρ *ᵥ q = q)
    (into : ∀ q, Restricted .constant false false false false q → E.activeAt t q →
      Restricted .constant false false false false (ρ *ᵥ q) ∧ Param.output (ρ *ᵥ q) = 0 ∧
        E.activeAt t (ρ *ᵥ q))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t k, |(e.matrix t k : ℝ)| ≤ C)
    (hσ : ∀ b l, |(σ b l : ℝ)| ≤ C) :
    Retracts ((presentMatrix e
      (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
      (select (Empty.elim : Empty → S.equations.α))
      (select (Empty.elim : Empty → S.shared.α))).map (Int.cast : ℤ → ℂ)) (f.active t)
      (rowConst S h d R L (((L.α ⊕ Unit ⊕ Coeff h d R) ⊕ Empty) ⊕ Empty) f.activeBound C
        (presentBound L h d R C) eρ) :=
  retracts_of_chart e g.activeFrame.bound_nonneg g.activeFrame t
    (fun _ => g.active t _ _ _ _ _ _ _) (fun h => Preliminary.noConfusion h) (fun _ h => h.1)
    hρ (fun q h => fix q h.1 h.2)
    (fun q hq ha => ⟨⟨(into q hq ha).1, (into q hq ha).2.1⟩, (into q hq ha).2.2⟩) hC
    (presentMatrix_bound e σ _ (abs_select_le _) (abs_select_le _) hC0 hC hσ)
    (pc_injective e σ) (pc_range' e σ)

/-- The row `pc` on the dormant flag, by the zero-output projection. -/
theorem retracts_pc_dormant (e : Presentation c L R)
    (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) (g : CentralFlags e E f energy m) (t : ℤ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t k, |(e.matrix t k : ℝ)| ≤ C)
    (hσ : ∀ b l, |(σ b l : ℝ)| ≤ C) :
    Retracts ((presentMatrix e
      (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
      (select (Empty.elim : Empty → S.equations.α))
      (select (Empty.elim : Empty → S.shared.α))).map (Int.cast : ℤ → ℂ)) (f.dormant t)
      (rowConst S h d R L (((L.α ⊕ Unit ⊕ Coeff h d R) ⊕ Empty) ⊕ Empty) f.dormantBound C
        (presentBound L h d R C)
        (Fintype.card (Param S h d R) * (Fintype.card (Param S h d R) * 2))) :=
  retracts_of_chart e g.dormantFrame.bound_nonneg g.dormantFrame t
    (fun _ => g.dormant t _ _ _ _ _ _ _) (fun h => Preliminary.noConfusion h) (fun _ h => h.1)
    entrySum_zeroOutput_le (fun _ h => zeroOutput_fix h.2)
    (fun q hq ha => ⟨⟨hq.zeroOutput, output_zeroOutput q⟩, E.dormant_zeroOutput ha⟩) hC
    (presentMatrix_bound e σ _ (abs_select_le _) (abs_select_le _) hC0 hC hσ)
    (pc_injective e σ) (pc_range' e σ)

open Classical in
/-- The row `full` on the active flag: the output stays free, so `ρ = 1`. -/
theorem retracts_top_active (e : Presentation c L R)
    (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) (g : CentralFlags e E f energy m) (t : ℤ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t k, |(e.matrix t k : ℝ)| ≤ C)
    (hσ : ∀ b l, |(σ b l : ℝ)| ≤ C) :
    Retracts ((presentMatrix e (shift σ * select (id : Source L h d R → Source L h d R))
      (select id) (select id)).map (Int.cast : ℤ → ℂ)) (f.active t)
      (rowConst S h d R L ((Source L h d R ⊕ S.equations.α) ⊕ S.shared.α) f.activeBound C
        (presentBound L h d R C) (Fintype.card (Param S h d R))) :=
  retracts_of_chart e g.activeFrame.bound_nonneg g.activeFrame t
    (fun _ => g.active t _ _ _ _ _ _ _) (fun h => Preliminary.noConfusion h) (fun _ h => h)
    entrySum_one.le (fun q _ => one_mulVec q)
    (fun q hq ha => ⟨(one_mulVec q).symm ▸ hq, (one_mulVec q).symm ▸ ha⟩) hC
    (presentMatrix_bound e σ _ (abs_select_le _) (abs_select_le _) hC0 hC hσ)
    (top_injective e σ) (top_range' e σ)

open Classical in
/-- The row `full` on the dormant flag, with `ρ = 1`. -/
theorem retracts_top_dormant (e : Presentation c L R)
    (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) (g : CentralFlags e E f energy m) (t : ℤ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t k, |(e.matrix t k : ℝ)| ≤ C)
    (hσ : ∀ b l, |(σ b l : ℝ)| ≤ C) :
    Retracts ((presentMatrix e (shift σ * select (id : Source L h d R → Source L h d R))
      (select id) (select id)).map (Int.cast : ℤ → ℂ)) (f.dormant t)
      (rowConst S h d R L ((Source L h d R ⊕ S.equations.α) ⊕ S.shared.α) f.dormantBound C
        (presentBound L h d R C) (Fintype.card (Param S h d R))) :=
  retracts_of_chart e g.dormantFrame.bound_nonneg g.dormantFrame t
    (fun _ => g.dormant t _ _ _ _ _ _ _) (fun h => Preliminary.noConfusion h) (fun _ h => h)
    entrySum_one.le (fun q _ => one_mulVec q)
    (fun q hq ha => ⟨(one_mulVec q).symm ▸ hq, (one_mulVec q).symm ▸ ha⟩) hC
    (presentMatrix_bound e σ _ (abs_select_le _) (abs_select_le _) hC0 hC hσ)
    (top_injective e σ) (top_range' e σ)

end Rows

end Row

end
end SectionConjecture.LogBound.JointPlan.Centres
