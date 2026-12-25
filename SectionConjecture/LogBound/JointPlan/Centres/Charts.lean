import SectionConjecture.LogBound.JointPlan.Centres.Pair
import SectionConjecture.LogBound.RankTests.Lengths

/-!
# Integral charts of the ten restrictions

Lemma 17.1 (`lem:table`), the charts of the rank calculation on the
central frames. Each chart reads the label coordinates of its
restriction through an explicit integral matrix, and the same matrix
gives the complex restriction used by the central flags.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet Matrix
open MarkedWires Flags Ranks Register

/-- The matrix whose column `j` is the coordinate vector at `σ j`. -/
def select {T D : Type} [DecidableEq T] (σ : D → T) : Matrix T D ℤ :=
  fun t j => if σ j = t then 1 else 0

section Select

variable {T D M : Type} [DecidableEq T] [Fintype D] [AddCommGroup M] {σ : D → T}

theorem mv_select (hσ : Function.Injective σ) (x : D → M) (j : D) :
    mv (select σ) x (σ j) = x j := by
  rw [mv_apply, Finset.sum_eq_single j]
  · simp [select]
  · intro k _ hk
    simp [select, hσ.ne hk]
  · simp

theorem mv_select_off (x : D → M) (t : T) (ht : ∀ j, σ j ≠ t) :
    mv (select σ) x t = 0 := by
  simp [mv_apply, select, ht]

theorem mv_select_injective (hσ : Function.Injective σ) :
    Function.Injective (mv (R := ℤ) (select σ) : (D → M) → (T → M)) := by
  intro x y h
  funext j
  rw [← mv_select hσ x j, ← mv_select hσ y j, h]

end Select

/-- A chart from injective additive parametrizations of the
restrictions whose label coordinates are read by the given integral
matrices. The matrices are the chart's by definition. -/
def chartOf {A : ℕ → Type} [∀ j, AddCommGroup (A j)] {T : Type} {r : ℕ → Region}
    {p : ∀ j, A j ≃+ Columns T (r j)} {D : FI} {X : Restrictions A}
    (F : ℕ → Matrix T D.α ℤ) (ψ : ∀ j, Columns D.α (r j) →+ A j)
    (inj : ∀ j, Function.Injective (ψ j)) (range : ∀ j, (ψ j).range = X j)
    (coord : ∀ j x, p j (ψ j x) = mv (F j) x) : RankTests.Chart p D X where
  g j := (AddMonoidHom.ofInjective (inj j)).trans (AddEquiv.addSubgroupCongr (range j))
  F := F
  coordinates j x := coord j x

theorem chartOf_F {A : ℕ → Type} [∀ j, AddCommGroup (A j)] {T : Type} {r : ℕ → Region}
    {p : ∀ j, A j ≃+ Columns T (r j)} {D : FI} {X : Restrictions A}
    (F : ℕ → Matrix T D.α ℤ) (ψ : ∀ j, Columns D.α (r j) →+ A j)
    (inj : ∀ j, Function.Injective (ψ j)) (range : ∀ j, (ψ j).range = X j)
    (coord : ∀ j x, p j (ψ j x) = mv (F j) x) :
    (chartOf F ψ inj range coord : RankTests.Chart p D X).F = F := rfl

section Selection

variable {A : Type} [AddCommGroup A] {T : Type} [DecidableEq T] {K : Region}
  {D : Type} [Fintype D] {σ : D → T}

/-- Parametrize by the coordinates on the selected labels. -/
def selectParam (p : A ≃+ Columns T K) (σ : D → T) : Columns D K →+ A :=
  p.symm.toAddMonoidHom.comp (mvAdd (R := ℤ) (select σ))

theorem selectParam_injective (p : A ≃+ Columns T K) (hσ : Function.Injective σ) :
    Function.Injective (selectParam p σ) :=
  p.symm.injective.comp (mv_select_injective hσ)

theorem selectParam_coord (p : A ≃+ Columns T K) (σ : D → T) (x : Columns D K) :
    p (selectParam p σ x) = mv (select σ) x :=
  p.apply_symm_apply _

/-- A subgroup cut out by the vanishing of the unselected labels is
the range of the selection. -/
theorem selectParam_range (p : A ≃+ Columns T K) (hσ : Function.Injective σ)
    (X : AddSubgroup A) (hX : ∀ y, y ∈ X ↔ ∀ t, (∀ j, σ j ≠ t) → p y t = 0) :
    (selectParam p σ).range = X := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rw [hX]
    intro t ht
    rw [selectParam_coord]
    exact mv_select_off x t ht
  · intro hy
    refine ⟨fun j => p y (σ j), p.injective ?_⟩
    rw [selectParam_coord]
    funext t
    by_cases ht : ∃ j, σ j = t
    · obtain ⟨j, rfl⟩ := ht
      exact mv_select hσ _ j
    · push Not at ht
      rw [mv_select_off _ t ht, (hX y).1 hy t ht]

end Selection

section Scalar

variable {S : Shape} {h d : ℕ} (a : Family S h d) (s : ℕ) (w : ℕ → ℕ)

/-- A chart of a restriction of the scalar list cut out by the
vanishing of the unselected labels, with constant selection matrix. -/
def scalarChart {D : FI} (σ : D.α → S.shared.α) (hσ : Function.Injective σ)
    (X : Restrictions fun k => ((a.diagram s).r k).B)
    (hX : ∀ j y, y ∈ X (w j) ↔
      ∀ t, (∀ i, σ i ≠ t) → (a.labels s w).right j y t = 0) :
    RankTests.Chart (a.labels s w).right D (along w X) :=
  chartOf (fun _ => select σ) (fun j => selectParam ((a.labels s w).right j) σ)
    (fun _ => selectParam_injective _ hσ) (fun j => selectParam_range _ hσ _ (hX j))
    (fun _ x => selectParam_coord _ σ x)

variable {a s w}

theorem short_c {K : Region} (y : S.short K) : S.shortLabels K y (Sum.inl ()) = y.1 := rfl

theorem short_x {K : Region} (y : S.short K) (i : S.inputs.α) :
    S.shortLabels K y (Sum.inr (Sum.inl i)) = y.2.1 i := rfl

theorem short_n {K : Region} (y : S.short K) (i : S.inputs.α) :
    S.shortLabels K y (Sum.inr (Sum.inr (Sum.inl i))) = y.2.2.1 i := rfl

theorem short_o {K : Region} (y : S.short K) (i : S.output.α) :
    S.shortLabels K y (Sum.inr (Sum.inr (Sum.inr i))) = y.2.2.2 i := rfl

/-- `C` and `X` on the scalar list. -/
def cxLabels : Unit ⊕ S.inputs.α → S.shared.α :=
  Sum.elim Sum.inl fun i => Sum.inr (Sum.inl i)

/-- `C` alone. -/
def cLabels : Unit → S.shared.α := Sum.inl

/-- `C`, `X` and `O`. -/
def cxoLabels : Unit ⊕ S.inputs.α ⊕ S.output.α → S.shared.α :=
  Sum.elim Sum.inl (Sum.elim (fun i => Sum.inr (Sum.inl i)) fun o => Sum.inr (Sum.inr (Sum.inr o)))

/-- `C` and `N`. -/
def cnLabels : Unit ⊕ S.inputs.α → S.shared.α :=
  Sum.elim Sum.inl fun i => Sum.inr (Sum.inr (Sum.inl i))

theorem cxLabels_injective : Function.Injective (cxLabels (S := S)) := by
  rintro (_ | _) (_ | _) h <;> cases h <;> rfl

theorem cLabels_injective : Function.Injective (cLabels (S := S)) := by
  rintro _ _ h; cases h; rfl

theorem cxoLabels_injective : Function.Injective (cxoLabels (S := S)) := by
  rintro (_ | _ | _) (_ | _ | _) h <;> cases h <;> rfl

theorem cnLabels_injective : Function.Injective (cnLabels (S := S)) := by
  rintro (_ | _) (_ | _) h <;> cases h <;> rfl

theorem mem_cx {K : Region} {c : Central S K h d} {s : ℕ} {ν : Request h d}
    (y : (c.registers s ν).B) :
    y ∈ (c.registers s ν).cx ↔ ∀ t, (∀ i, cxLabels i ≠ t) → S.shortLabels K y t = 0 := by
  simp only [Registers.cx, AddSubgroup.mem_prod, AddSubgroup.mem_top, AddSubgroup.mem_bot,
    true_and]
  constructor
  · intro hy t ht
    rcases t with u | i | i | o
    · exact absurd rfl (ht (Sum.inl u))
    · exact absurd rfl (ht (Sum.inr i))
    · exact (short_n (K := K) y _).trans (by rw [hy]; rfl)
    · exact (short_o (K := K) y _).trans (by rw [hy]; rfl)
  · intro hy
    refine Prod.ext (funext fun i => ?_) (funext fun o => ?_)
    · exact (short_n y i).symm.trans (hy _ (by rintro (_ | _) h <;> cases h))
    · exact (short_o y o).symm.trans (hy _ (by rintro (_ | _) h <;> cases h))

theorem mem_c {K : Region} {c : Central S K h d} {s : ℕ} {ν : Request h d}
    (y : (c.registers s ν).B) :
    y ∈ (c.registers s ν).c ↔ ∀ t, (∀ i, cLabels i ≠ t) → S.shortLabels K y t = 0 := by
  simp only [Registers.c, AddSubgroup.mem_prod, AddSubgroup.mem_top, AddSubgroup.mem_bot,
    true_and]
  constructor
  · intro hy t ht
    rcases t with u | i | i | o
    · exact absurd rfl (ht u)
    · exact (short_x (K := K) y _).trans (by rw [hy]; rfl)
    · exact (short_n (K := K) y _).trans (by rw [hy]; rfl)
    · exact (short_o (K := K) y _).trans (by rw [hy]; rfl)
  · intro hy
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun o => ?_))
    · exact (short_x y i).symm.trans (hy _ (by rintro _ h; cases h))
    · exact (short_n y i).symm.trans (hy _ (by rintro _ h; cases h))
    · exact (short_o y o).symm.trans (hy _ (by rintro _ h; cases h))

theorem mem_cxo {K : Region} {c : Central S K h d} {s : ℕ} {ν : Request h d}
    (y : (c.registers s ν).B) :
    y ∈ (c.registers s ν).cxo ↔ ∀ t, (∀ i, cxoLabels i ≠ t) → S.shortLabels K y t = 0 := by
  simp only [Registers.cxo, AddSubgroup.mem_prod, AddSubgroup.mem_top, AddSubgroup.mem_bot,
    true_and, and_true]
  constructor
  · intro hy t ht
    rcases t with u | i | i | o
    · exact absurd rfl (ht (Sum.inl u))
    · exact absurd rfl (ht (Sum.inr (Sum.inl i)))
    · exact (short_n (K := K) y _).trans (by rw [hy]; rfl)
    · exact absurd rfl (ht (Sum.inr (Sum.inr o)))
  · intro hy
    funext i
    exact (short_n y i).symm.trans (hy _ (by rintro (_ | _ | _) h <;> cases h))

theorem mem_cn {K : Region} {c : Central S K h d} {s : ℕ} {ν : Request h d}
    (y : (c.registers s ν).B) :
    y ∈ (c.registers s ν).cn ↔ ∀ t, (∀ i, cnLabels i ≠ t) → S.shortLabels K y t = 0 := by
  simp only [Registers.cn, AddSubgroup.mem_prod, AddSubgroup.mem_top, AddSubgroup.mem_bot,
    true_and]
  constructor
  · intro hy t ht
    rcases t with u | i | i | o
    · exact absurd rfl (ht (Sum.inl u))
    · exact (short_x (K := K) y _).trans (by rw [hy.1]; rfl)
    · exact absurd rfl (ht (Sum.inr i))
    · exact (short_o (K := K) y _).trans (by rw [hy.2]; rfl)
  · intro hy
    refine ⟨funext fun i => ?_, funext fun o => ?_⟩
    · exact (short_x y i).symm.trans (hy _ (by rintro (_ | _) h <;> cases h))
    · exact (short_o y o).symm.trans (hy _ (by rintro (_ | _) h <;> cases h))

variable (a s w)

/-- The chart of `cx`: `C` and `X` free. -/
def cxChart : RankTests.Chart (a.labels s w).right (FI.of (Unit ⊕ S.inputs.α))
    (along w fun k => ((a.diagram s).r k).cx) :=
  scalarChart a s w cxLabels cxLabels_injective _ fun j y => by
    exact mem_cx (c := a.view (w j)) (s := s) (ν := DigitBlocks.origin h d) y

/-- The chart of `c`: only `C`. -/
def cChart : RankTests.Chart (a.labels s w).right (FI.of Unit)
    (along w fun k => ((a.diagram s).r k).c) :=
  scalarChart a s w cLabels cLabels_injective _ fun j y => by
    exact mem_c (c := a.view (w j)) (s := s) (ν := DigitBlocks.origin h d) y

/-- The chart of `cxo`: `C`, `X` and `O` free. -/
def cxoChart : RankTests.Chart (a.labels s w).right (FI.of (Unit ⊕ S.inputs.α ⊕ S.output.α))
    (along w fun k => ((a.diagram s).r k).cxo) :=
  scalarChart a s w cxoLabels cxoLabels_injective _ fun j y => by
    exact mem_cxo (c := a.view (w j)) (s := s) (ν := DigitBlocks.origin h d) y

/-- The chart of `cn`: `C` and `N` free. -/
def cnChart : RankTests.Chart (a.labels s w).right (FI.of (Unit ⊕ S.inputs.α))
    (along w fun k => ((a.diagram s).r k).cn) :=
  scalarChart a s w cnLabels cnLabels_injective _ fun j y => by
    exact mem_cn (c := a.view (w j)) (s := s) (ν := DigitBlocks.origin h d) y

theorem cxChart_F : (cxChart a s w).F = fun _ => select cxLabels := rfl
theorem cChart_F : (cChart a s w).F = fun _ => select cLabels := rfl
theorem cxoChart_F : (cxoChart a s w).F = fun _ => select cxoLabels := rfl
theorem cnChart_F : (cnChart a s w).F = fun _ => select cnLabels := rfl

end Scalar

section Present

variable {S : Shape} {K : Region} {h d R : ℕ} {L : FI} {c : Central S K h d}

/-- Shift the kernel coordinates by `σ` of the `P` and `D` columns. -/
def shiftPart (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) :
    Matrix (Source L h d R) (Source L h d R) ℤ
  | .inl l, .inr b => σ b l
  | _, _ => 0

theorem shiftPart_inl (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) (i : Source L h d R)
    (l : L.α) : shiftPart σ i (.inl l) = 0 := by
  rcases i with _ | _ <;> rfl

theorem shiftPart_inr (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) (b : Request h d ⊕ Coeff h d R)
    (j : Source L h d R) : shiftPart σ (.inr b) j = 0 := by
  rcases j with _ | _ <;> rfl

/-- The unimodular change `z ↦ z + σ(P, D)` of the source parameters. -/
def shift (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) :
    Matrix (Source L h d R) (Source L h d R) ℤ :=
  1 + shiftPart σ

theorem shiftPart_mul (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) :
    shiftPart σ * shiftPart σ = 0 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases j with l | b
  · rw [shiftPart_inl, zero_mul]
  · rw [shiftPart_inr, mul_zero]

theorem shift_mul_inv (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) :
    (1 - shiftPart σ) * shift σ = 1 := by
  rw [shift, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, shiftPart_mul]
  simp

theorem shift_inv_mul (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) :
    shift σ * (1 - shiftPart σ) = 1 := by
  rw [shift, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, shiftPart_mul]
  simp

/-- The shift does not change the `P` and `D` parameters. -/
theorem mv_shift_inr {M : Type} [AddCommGroup M] (σ : Request h d ⊕ Coeff h d R → L.α → ℤ)
    (x : Source L h d R → M) (b : Request h d ⊕ Coeff h d R) :
    mv (shift σ) x (.inr b) = x (.inr b) := by
  rw [shift, add_mv, one_mv, Pi.add_apply, add_eq_left, mv_apply]
  simp [shiftPart_inr]

theorem mv_shift_symm {M : Type} [AddCommGroup M] (σ : Request h d ⊕ Coeff h d R → L.α → ℤ)
    (x : Source L h d R → M) : mv (shift σ) (mv (1 - shiftPart σ) x) = x := by
  rw [← mul_mv, shift_inv_mul, one_mv]

theorem mv_shift_injective {M : Type} [AddCommGroup M]
    (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) :
    Function.Injective (mv (R := ℤ) (shift σ) : (Source L h d R → M) → _) := by
  intro x y e
  rw [← one_mv (R := ℤ) x, ← one_mv (R := ℤ) y, ← shift_mul_inv σ, mul_mv, mul_mv, e]

/-- After the shift, a selection containing every kernel column has
exactly the parameters vanishing off the selected `P` and `D` columns. -/
theorem shift_select_range {M : Type} [AddCommGroup M] {Ds : Type} [Fintype Ds]
    (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) {τ : Ds → Source L h d R}
    (hτ : Function.Injective τ) (hL : ∀ l, ∃ i, τ i = .inl l) (v : Source L h d R → M) :
    (∃ x, mv (shift σ * select τ) x = v) ↔ ∀ b, (∀ i, τ i ≠ .inr b) → v (.inr b) = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ b hb
    rw [mul_mv, mv_shift_inr]
    exact mv_select_off x _ hb
  · intro hv
    set v' := mv (1 - shiftPart σ) v
    have hv' : ∀ t, (∀ i, τ i ≠ t) → v' t = 0 := by
      rintro (l | b) ht
      · obtain ⟨i, hi⟩ := hL l
        exact absurd hi (ht i)
      · rw [← mv_shift_inr σ v' b, mv_shift_symm]
        exact hv b ht
    refine ⟨fun i => v' (τ i), ?_⟩
    rw [mul_mv, ← mv_shift_symm σ v]
    congr 1
    funext t
    by_cases ht : ∃ i, τ i = t
    · obtain ⟨i, rfl⟩ := ht
      exact mv_select hτ _ i
    · push Not at ht
      rw [mv_select_off _ t ht]
      exact (hv' t ht).symm

variable (e : Presentation c L R) {Ds DI Dh : Type} [Fintype Ds] [Fintype DI] [Fintype Dh]

/-- The integral columns of a restriction of the long list: source
parameters through the presentation, then equations and scalars. -/
def presentParam (Es : Matrix (Source L h d R) Ds ℤ) (EI : Matrix S.equations.α DI ℤ)
    (Eh : Matrix S.shared.α Dh ℤ) : Columns ((Ds ⊕ DI) ⊕ Dh) K →+ S.long K :=
  ((c.raw.subtype.comp (e.basis.toAddMonoidHom.comp ((mvAdd Es).comp
      (AddMonoidHom.mk' (fun x i => x (.inl (.inl i))) fun _ _ => rfl)))).prod
    ((mvAdd EI).comp (AddMonoidHom.mk' (fun x i => x (.inl (.inr i))) fun _ _ => rfl))).prod
  ((S.shortLabels K).symm.toAddMonoidHom.comp
    ((mvAdd Eh).comp (AddMonoidHom.mk' (fun x i => x (.inr i)) fun _ _ => rfl)))

/-- The matrix of `presentParam` on the labels. -/
def presentMatrix (Es : Matrix (Source L h d R) Ds ℤ) (EI : Matrix S.equations.α DI ℤ)
    (Eh : Matrix S.shared.α Dh ℤ) : Matrix (S.extra.α ⊕ S.shared.α) ((Ds ⊕ DI) ⊕ Dh) ℤ
  | .inl (.inl t), .inl (.inl j) => (e.matrix * Es) t j
  | .inl (.inr t), .inl (.inr j) => EI t j
  | .inr t, .inr j => Eh t j
  | _, _ => 0

theorem presentParam_coord (Es : Matrix (Source L h d R) Ds ℤ)
    (EI : Matrix S.equations.α DI ℤ) (Eh : Matrix S.shared.α Dh ℤ) (x : Columns _ K) :
    S.longLabels K (presentParam e Es EI Eh x) = mv (presentMatrix e Es EI Eh) x := by
  funext t
  rcases t with (t | t) | t
  · change (e.basis _).val t = _
    rw [e.coordinates]
    simp only [AddMonoidHom.comp_apply, mvAdd_apply, AddMonoidHom.mk'_apply]
    rw [← mul_mv]
    simp [presentMatrix, mv_apply, Fintype.sum_sum_type]
  · change mv EI _ t = _
    simp [presentMatrix, mv_apply, Fintype.sum_sum_type]
  · change S.shortLabels K ((S.shortLabels K).symm _) t = _
    rw [AddEquiv.apply_symm_apply]
    simp [presentMatrix, mv_apply, Fintype.sum_sum_type]

theorem presentParam_injective {Es : Matrix (Source L h d R) Ds ℤ}
    {EI : Matrix S.equations.α DI ℤ} {Eh : Matrix S.shared.α Dh ℤ}
    (hs : Function.Injective (mv (R := ℤ) Es : Columns Ds K → _))
    (hI : Function.Injective (mv (R := ℤ) EI : Columns DI K → _))
    (hh : Function.Injective (mv (R := ℤ) Eh : Columns Dh K → _)) :
    Function.Injective (presentParam e Es EI Eh) := by
  intro x y hxy
  have h1 := congrArg (fun z => z.1.1) hxy
  have h2 := congrArg (fun z => z.1.2) hxy
  have h3 := congrArg (fun z => (S.shortLabels K) z.2) hxy
  simp only [presentParam, AddMonoidHom.prod_apply, AddMonoidHom.comp_apply,
    AddSubgroup.coe_subtype, AddEquiv.coe_toAddMonoidHom, mvAdd_apply,
    AddMonoidHom.mk'_apply, AddEquiv.apply_symm_apply] at h1 h2 h3
  have e1 := hs (e.basis.injective (Subtype.ext h1))
  have e2 := hI h2
  have e3 := hh h3
  funext t
  rcases t with (t | t) | t
  · exact congrFun e1 t
  · exact congrFun e2 t
  · exact congrFun e3 t

/-- The range of `presentParam` is the presented restriction once the
three blocks have the right ranges. -/
theorem presentParam_range (s : ℕ) (ν : Request h d) {Es : Matrix (Source L h d R) Ds ℤ}
    {EI : Matrix S.equations.α DI ℤ} {Eh : Matrix S.shared.α Dh ℤ}
    (U : AddSubgroup c.project.ker) (V : AddSubgroup (S.short K))
    (hU : ∀ v i, c.core (e.basis v) i ∈ U ↔ (∃ x, mv Es x = v) ∧ ∃ x, mv EI x = i)
    (hV : ∀ y, y ∈ V ↔ ∃ x, mv Eh x = S.shortLabels K y) :
    (presentParam e Es EI Eh).range = (c.registers s ν).present U V := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine (c.present_iff s ν U V (e.basis _) _ _).2
      ⟨(hU _ _).2 ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, (hV _).2 ⟨fun i => x (.inr i), ?_⟩⟩
    exact (AddEquiv.apply_symm_apply _ _).symm
  · rintro ⟨⟨q, y⟩, ⟨hq, hy⟩, rfl⟩
    let x0 : c.raw := ⟨q.val.val.1.1, q.val.property.1.1⟩
    have hq0 : q = c.core x0 q.val.val.1.2 := by
      apply Subtype.ext
      apply Subtype.ext
      refine Prod.ext rfl ?_
      exact (AddMonoidHom.mem_ker.mp q.property)
    have hq' : c.core (e.basis (e.basis.symm x0)) q.val.val.1.2 ∈ U := by
      rw [AddEquiv.apply_symm_apply, ← hq0]
      exact hq
    obtain ⟨⟨xs, hxs⟩, ⟨xI, hxI⟩⟩ := (hU _ _).1 hq'
    obtain ⟨xh, hxh⟩ := (hV y).1 hy
    refine ⟨Sum.elim (Sum.elim xs xI) xh, ?_⟩
    rw [hq0]
    refine Eq.trans ?_ (c.include_core s ν x0 _ y).symm
    change ((((e.basis (mv Es xs)).val, mv EI xI), (S.shortLabels K).symm (mv Eh xh)) :
      S.long K) = _
    rw [hxs, hxI, hxh, AddEquiv.apply_symm_apply]
    exact Prod.ext rfl ((S.shortLabels K).symm_apply_apply y)

end Present

section Restrictions

open DigitBlocks

variable {S : Shape} {K : Region} {h d R : ℕ} {L : FI} {c : Central S K h d}

theorem exists_select_iff {T D M : Type} [DecidableEq T] [Fintype D] [AddCommGroup M]
    {σ : D → T} (hσ : Function.Injective σ) (v : T → M) :
    (∃ x, mv (R := ℤ) (select σ) x = v) ↔ ∀ t, (∀ j, σ j ≠ t) → v t = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ t ht
    exact mv_select_off x t ht
  · intro hv
    refine ⟨fun j => v (σ j), funext fun t => ?_⟩
    by_cases ht : ∃ j, σ j = t
    · obtain ⟨j, rfl⟩ := ht
      exact mv_select hσ _ j
    · push Not at ht
      rw [mv_select_off _ t ht, hv t ht]

/-- At the last cut only the vanishing of the polynomial remains. -/
theorem core_mem_last (s : ℕ) (ν : Request h d) (x : c.raw) (i : Columns S.equations.α K) :
    c.core x i ∈ (c.registers s ν).level (s + 1) ↔ c.poly x = 0 := by
  have hb : deep (Block h d K.len) (Even.cut s K.len (s + 1)) = ⊥ := by
    rw [Even.last, deep_top]
  change c.poly x ∈ deep (Block h d K.len) (Even.cut s K.len (s + 1)) ↔ _
  rw [hb, AddSubgroup.mem_bot]

/-- The constant line with the equations zero. -/
theorem core_mem_pc (x : c.raw) (i : Columns S.equations.α K) :
    c.core x i ∈ c.coefficients.pc ↔
      c.poly x ∈ (AddMonoidHom.single (fun _ : Request h d => ZMod (2 ^ K.len))
        (origin h d)).range ∧ i = 0 := by
  change (c.poly x, i) ∈ ((AddMonoidHom.single (fun _ : Request h d => ZMod (2 ^ K.len))
    (origin h d)).range.prod (⊥ : AddSubgroup (Columns S.equations.α K))) ↔ _
  rw [AddSubgroup.mem_prod, AddSubgroup.mem_bot]

theorem write_single_origin {b : ℕ} (t : ZMod (2 ^ b)) :
    ShortTranslations.write (ZMod (2 ^ b)) h d (Pi.single (origin h d) t) = MvPolynomial.C t := by
  rw [ShortTranslations.write, Fintype.linearCombination_apply_single]
  simp [ShortTranslations.term, origin, MvPolynomial.smul_eq_C_mul]

theorem write_injective' {b : ℕ} :
    Function.Injective (ShortTranslations.write (ZMod (2 ^ b)) h d) :=
  fun _ _ he => (ShortTranslations.basis (ZMod (2 ^ b)) h d).injective (Subtype.ext he)

/-- The frame sends constants to constants. -/
theorem act_single_origin {b : ℕ} (f : ShortTranslations.Frame h b) (t : ZMod (2 ^ b)) :
    f.act d (Pi.single (origin h d) t) = Pi.single (origin h d) (f.χ.val ^ f.weight * t) := by
  apply write_injective'
  rw [ShortTranslations.Frame.identity, write_single_origin, write_single_origin,
    MvPolynomial.aeval_C, MvPolynomial.smul_eq_C_mul, MvPolynomial.algebraMap_eq, ← map_mul]

theorem act_mem_constant {b : ℕ} (f : ShortTranslations.Frame h b) (x : Block h d b) :
    f.act d x ∈ (AddMonoidHom.single (fun _ : Request h d => ZMod (2 ^ b)) (origin h d)).range ↔
      x ∈ (AddMonoidHom.single (fun _ : Request h d => ZMod (2 ^ b)) (origin h d)).range := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨((f.χ ^ f.weight)⁻¹ : (ZMod (2 ^ b))ˣ).val * t, (f.act d).injective ?_⟩
    rw [AddMonoidHom.single_apply, act_single_origin, ← mul_assoc, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, ← ht, AddMonoidHom.single_apply]
  · rintro ⟨t, rfl⟩
    exact ⟨_, (act_single_origin f t).symm⟩

end Restrictions

section Rows

open DigitBlocks

variable {S : Shape} {h d R : ℕ} {L : FI} (a : Family S h d) (s : ℕ) (w : ℕ → ℕ)
  (e : ∀ j, Presentation (a.view (w j)) L R)

/-- A chart of a presented restriction of the long list. -/
def presentChart {Ds DI Dh : Type} [DecidableEq Ds] [Fintype Ds] [DecidableEq DI] [Fintype DI]
    [DecidableEq Dh] [Fintype Dh]
    (Es : ℕ → Matrix (Source L h d R) Ds ℤ) (EI : Matrix S.equations.α DI ℤ)
    (Eh : Matrix S.shared.α Dh ℤ) (X : Restrictions fun k => ((a.diagram s).r k).A)
    (hs : ∀ j, Function.Injective (mv (R := ℤ) (Es j) : Columns Ds (a.band (w j)) → _))
    (hI : ∀ K, Function.Injective (mv (R := ℤ) EI : Columns DI K → _))
    (hh : ∀ K, Function.Injective (mv (R := ℤ) Eh : Columns Dh K → _))
    (U : ∀ j, AddSubgroup (a.view (w j)).project.ker)
    (V : ∀ j, AddSubgroup (S.short (a.band (w j))))
    (hX : ∀ j, X (w j) = ((a.view (w j)).registers s (origin h d)).present (U j) (V j))
    (hU : ∀ j v i, (a.view (w j)).core ((e j).basis v) i ∈ U j ↔
      (∃ x, mv (Es j) x = v) ∧ ∃ x, mv EI x = i)
    (hV : ∀ j y, y ∈ V j ↔ ∃ x, mv Eh x = S.shortLabels (a.band (w j)) y) :
    RankTests.Chart (a.labels s w).left (FI.of ((Ds ⊕ DI) ⊕ Dh)) (along w X) :=
  chartOf (fun j => presentMatrix (e j) (Es j) EI Eh) (fun j => presentParam (e j) (Es j) EI Eh)
    (fun j => presentParam_injective _ (hs j) (hI _) (hh _))
    (fun j => (presentParam_range _ s _ (U j) (V j) (hU j) (hV j)).trans (hX j).symm)
    (fun _ x => presentParam_coord _ _ _ _ x)

/-- The labels of the source parameters kept by each row. -/
def lastLabels : L.α ⊕ Coeff h d R → Source L h d R :=
  Sum.elim Sum.inl fun z => Sum.inr (Sum.inr z)

def pcLabels : L.α ⊕ Unit ⊕ Coeff h d R → Source L h d R :=
  Sum.elim Sum.inl (Sum.elim (fun _ => Sum.inr (Sum.inl (origin h d))) fun z => Sum.inr (Sum.inr z))

/-- The requests other than the origin. -/
abbrev NonOrigin (h d : ℕ) := {μ : Request h d // μ ≠ origin h d}

instance : DecidableEq (NonOrigin h d) := fun x y =>
  decidable_of_iff (x.val = y.val) Subtype.ext_iff.symm

def phLabels : L.α ⊕ NonOrigin h d ⊕ Coeff h d R → Source L h d R :=
  Sum.elim Sum.inl (Sum.elim (fun μ => Sum.inr (Sum.inl μ.val)) fun z => Sum.inr (Sum.inr z))

theorem lastLabels_injective :
    Function.Injective (lastLabels (L := L) (h := h) (d := d) (R := R)) := by
  rintro (_ | _) (_ | _) e <;> cases e <;> rfl

theorem pcLabels_injective : Function.Injective (pcLabels (L := L) (h := h) (d := d) (R := R)) := by
  rintro (_ | _ | _) (_ | _ | _) e <;> cases e <;> rfl

theorem phLabels_injective : Function.Injective (phLabels (L := L) (h := h) (d := d) (R := R)) := by
  rintro (_ | ⟨_, _⟩ | _) (_ | ⟨_, _⟩ | _) e <;> cases e <;> rfl

variable {a s w}

theorem shift_select_injective {M : Type} [AddCommGroup M] {Ds : Type} [Fintype Ds]
    {τ : Ds → Source L h d R} (hτ : Function.Injective τ)
    (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) :
    Function.Injective (mv (R := ℤ) (shift σ * select τ) : (Ds → M) → _) := by
  intro x y hxy
  rw [mul_mv, mul_mv] at hxy
  exact mv_select_injective hτ (mv_shift_injective σ hxy)

theorem empty_injective {K : Region} {T : Type} [DecidableEq T] :
    Function.Injective (mv (R := ℤ) (select (Empty.elim : Empty → T)) : Columns Empty K → _) :=
  mv_select_injective fun x => x.elim

theorem exists_select_empty {M T : Type} [DecidableEq T] [AddCommGroup M] (v : T → M) :
    (∃ x, mv (R := ℤ) (select (Empty.elim : Empty → T)) x = v) ↔ v = 0 := by
  rw [exists_select_iff fun x => x.elim]
  exact ⟨fun hv => funext fun t => hv t fun j => j.elim, fun hv t _ => congrFun hv t⟩

theorem exists_select_id {M T : Type} [DecidableEq T] [Fintype T] [AddCommGroup M] (v : T → M) :
    ∃ x, mv (R := ℤ) (select (id : T → T)) x = v :=
  (exists_select_iff Function.injective_id v).2 fun t ht => absurd rfl (ht t)

theorem mem_constant_iff {b : ℕ} (x : Block h d b) :
    x ∈ (AddMonoidHom.single (fun _ : Request h d => ZMod (2 ^ b)) (origin h d)).range ↔
      ∀ μ, μ ≠ origin h d → x μ = 0 := by
  constructor
  · rintro ⟨t, rfl⟩ μ hμ
    simp [AddMonoidHom.single_apply, Pi.single_eq_of_ne hμ]
  · intro hx
    refine ⟨x (origin h d), funext fun μ => ?_⟩
    rw [AddMonoidHom.single_apply]
    by_cases hμ : μ = origin h d
    · subst hμ; exact Pi.single_eq_same _ _
    · rw [Pi.single_eq_of_ne hμ, hx μ hμ]

/-- `X` against `-N` on the scalar list. -/
def oppositeMatrix : Matrix S.shared.α S.inputs.α ℤ
  | .inr (.inl i), j => if i = j then 1 else 0
  | .inr (.inr (.inl i)), j => if i = j then -1 else 0
  | _, _ => 0

theorem mv_opposite_elim {M : Type} [AddCommGroup M] (x : S.inputs.α → M) :
    mv oppositeMatrix x = Sum.elim (fun _ => 0) (Sum.elim x (Sum.elim (-x) 0)) := by
  funext t
  rcases t with u | i | i | o
  · change ∑ j, oppositeMatrix (Sum.inl u) j • x j = 0
    exact Finset.sum_eq_zero fun j _ => by
      rw [show oppositeMatrix (S := S) (Sum.inl u) j = 0 from rfl, zero_smul]
  · change ∑ j, oppositeMatrix (Sum.inr (Sum.inl i)) j • x j = x i
    rw [Finset.sum_eq_single i]
    · rw [show oppositeMatrix (S := S) (Sum.inr (Sum.inl i)) i = 1 from
        ite_eq_left_iff.2 fun h => absurd rfl h, one_smul]
    · intro j _ hj
      rw [show oppositeMatrix (S := S) (Sum.inr (Sum.inl i)) j = 0 from
          ite_eq_right_iff.2 fun h => absurd h (Ne.symm hj),
        zero_smul]
    · simp
  · change ∑ j, oppositeMatrix (Sum.inr (Sum.inr (Sum.inl i))) j • x j = -x i
    rw [Finset.sum_eq_single i]
    · rw [show oppositeMatrix (S := S) (Sum.inr (Sum.inr (Sum.inl i))) i = -1 from
        ite_eq_left_iff.2 fun h => absurd rfl h,
        neg_one_smul]
    · intro j _ hj
      rw [show oppositeMatrix (S := S) (Sum.inr (Sum.inr (Sum.inl i))) j = 0 from
        ite_eq_right_iff.2 fun h => absurd h (Ne.symm hj), zero_smul]
    · simp
  · change ∑ j, oppositeMatrix (Sum.inr (Sum.inr (Sum.inr o))) j • x j = 0
    exact Finset.sum_eq_zero fun j _ => by
      rw [show oppositeMatrix (S := S) (Sum.inr (Sum.inr (Sum.inr o))) j = 0 from rfl, zero_smul]

theorem mv_opposite {K : Region} (x : Columns S.inputs.α K) :
    mv oppositeMatrix x = S.shortLabels K ((0, x, -x, 0) : S.short K) :=
  mv_opposite_elim x

theorem oppositeMatrix_injective {K : Region} :
    Function.Injective (mv (R := ℤ) oppositeMatrix : Columns S.inputs.α K → _) := by
  intro x y hxy
  rw [mv_opposite, mv_opposite] at hxy
  exact congrArg (fun z : S.short K => z.2.1) ((S.shortLabels K).injective hxy)

variable (a s w) (σ : ℕ → Request h d ⊕ Coeff h d R → L.α → ℤ)

/-- PI: `U 0`, all source parameters and equations, no scalars. -/
def startChart : RankTests.Chart (a.labels s w).left
    (FI.of ((Source L h d R ⊕ S.equations.α) ⊕ Empty))
    (along w fun k => ((a.diagram s).r k).U 0) :=
  presentChart a s w e (fun j => shift (σ j) * select id) (select id) (select Empty.elim) _
    (fun j => shift_select_injective Function.injective_id (σ j))
    (fun _ => mv_select_injective Function.injective_id) (fun _ => empty_injective)
    (fun j => ((a.view (w j)).registers s (origin h d)).level 0) (fun _ => ⊥) (fun _ => rfl)
    (fun j v i => by
      have h0 := ((a.view (w j)).registers s (origin h d)).start
      refine ⟨fun _ => ⟨?_, exists_select_id i⟩, fun _ => ?_⟩
      · rw [shift_select_range (σ j) Function.injective_id fun l => ⟨.inl l, rfl⟩]
        exact fun b hb => absurd rfl (hb (.inr b))
      · rw [h0]; exact AddSubgroup.mem_top _)
    (fun j y => by rw [AddSubgroup.mem_bot, exists_select_empty, AddEquiv.map_eq_zero_iff])

/-- Equations: `U (s+1)`, `P = 0`. -/
def lastChart : RankTests.Chart (a.labels s w).left
    (FI.of (((L.α ⊕ Coeff h d R) ⊕ S.equations.α) ⊕ Empty))
    (along w fun k => ((a.diagram s).r k).U ((a.diagram s).s + 1)) :=
  presentChart a s w e (fun j => shift (σ j) * select lastLabels) (select id) (select Empty.elim) _
    (fun j => shift_select_injective lastLabels_injective (σ j))
    (fun _ => mv_select_injective Function.injective_id) (fun _ => empty_injective)
    (fun j => ((a.view (w j)).registers s (origin h d)).level (s + 1)) (fun _ => ⊥) (fun _ => rfl)
    (fun j v i => by
      refine (core_mem_last s (origin h d) _ i).trans ?_
      rw [(e j).poly_eq_zero_iff,
        shift_select_range (σ j) lastLabels_injective fun l => ⟨.inl l, rfl⟩]
      refine ⟨fun hv => ⟨fun b hb => ?_, exists_select_id i⟩,
        fun hv => funext fun μ => hv.1 (.inl μ) ?_⟩
      · rcases b with μ | z
        · exact congrFun hv μ
        · exact absurd rfl (hb (.inr z))
      · rintro (_ | _) hk <;> cases hk)
    (fun j y => by rw [AddSubgroup.mem_bot, exists_select_empty, AddEquiv.map_eq_zero_iff])

theorem pc_source {M : Type} [AddCommGroup M] (σ : Request h d ⊕ Coeff h d R → L.α → ℤ)
    (v : Source L h d R → M) :
    (∃ x, mv (R := ℤ) (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R))) x = v) ↔
      ∀ μ, μ ≠ origin h d → v (.inr (.inl μ)) = 0 := by
  rw [shift_select_range σ pcLabels_injective fun l => ⟨.inl l, rfl⟩]
  constructor
  · intro hv μ hμ
    exact hv (.inl μ) (by rintro (_ | _ | _) hk <;> cases hk; exact hμ rfl)
  · rintro hv (μ | z) hb
    · exact hv μ fun hμ => hb (.inr (.inl ())) (by rw [hμ]; rfl)
    · exact absurd rfl (hb (.inr (.inr z)))

theorem pc_core (j : ℕ) (v : Columns (Source L h d R) (a.band (w j))) (i) :
    (a.view (w j)).core ((e j).basis v) i ∈ (a.view (w j)).coefficients.pc ↔
      (∃ x, mv (R := ℤ) (shift (σ j) * select (pcLabels (L := L) (h := h) (d := d) (R := R))) x =
        v) ∧
        ∃ x, mv (R := ℤ) (select (Empty.elim : Empty → S.equations.α)) x = i := by
  rw [core_mem_pc, (e j).polynomial, act_mem_constant, mem_constant_iff, pc_source,
    exists_select_empty]

/-- pc: the constant line with the equations zero, no scalars. -/
def pcChart : RankTests.Chart (a.labels s w).left
    (FI.of (((L.α ⊕ Unit ⊕ Coeff h d R) ⊕ Empty) ⊕ Empty))
    (along w fun k => ((a.diagram s).r k).present ((a.diagram s).layout k).pc ⊥) :=
  presentChart a s w e (fun j => shift (σ j) * select pcLabels) (select Empty.elim)
    (select Empty.elim) _
    (fun j => shift_select_injective pcLabels_injective (σ j))
    (fun _ => empty_injective) (fun _ => empty_injective)
    (fun j => (a.view (w j)).coefficients.pc) (fun _ => ⊥) (fun _ => rfl) (pc_core a w e σ)
    (fun j y => by rw [AddSubgroup.mem_bot, exists_select_empty, AddEquiv.map_eq_zero_iff])

/-- pcC: the constant line with the equations zero and `C` free. -/
def pcCChart : RankTests.Chart (a.labels s w).left
    (FI.of (((L.α ⊕ Unit ⊕ Coeff h d R) ⊕ Empty) ⊕ Unit))
    (along w fun k => ((a.diagram s).r k).present ((a.diagram s).layout k).pc
      ((a.diagram s).r k).c) :=
  presentChart a s w e (fun j => shift (σ j) * select pcLabels) (select Empty.elim)
    (select cLabels) _
    (fun j => shift_select_injective pcLabels_injective (σ j))
    (fun _ => empty_injective) (fun _ => mv_select_injective cLabels_injective)
    (fun j => (a.view (w j)).coefficients.pc)
    (fun j => ((a.view (w j)).registers s (origin h d)).c) (fun _ => rfl) (pc_core a w e σ)
    (fun j y => by
      rw [exists_select_iff cLabels_injective]
      exact mem_c (c := a.view (w j)) (s := s) (ν := origin h d) y)

/-- top: the whole presented subgroup. -/
def topChart : RankTests.Chart (a.labels s w).left
    (FI.of ((Source L h d R ⊕ S.equations.α) ⊕ S.shared.α))
    (along w fun k => ((a.diagram s).r k).full) :=
  presentChart a s w e (fun j => shift (σ j) * select id) (select id) (select id) _
    (fun j => shift_select_injective Function.injective_id (σ j))
    (fun _ => mv_select_injective Function.injective_id)
    (fun _ => mv_select_injective Function.injective_id)
    (fun _ => ⊤) (fun _ => ⊤) (fun _ => rfl)
    (fun j v i => by
      refine ⟨fun _ => ⟨?_, exists_select_id i⟩, fun _ => AddSubgroup.mem_top _⟩
      rw [shift_select_range (σ j) Function.injective_id fun l => ⟨.inl l, rfl⟩]
      exact fun b hb => absurd rfl (hb (.inr b)))
    (fun j y => ⟨fun _ => exists_select_id _, fun _ => AddSubgroup.mem_top _⟩)

/-- G on the arc: `P(0) = 0` and the opposite graph `N = -X`. -/
def phChart (hc : ∀ j, (e j).frame.c = 0) : RankTests.Chart (a.labels s w).left
    (FI.of (((L.α ⊕ NonOrigin h d ⊕ Coeff h d R) ⊕ S.equations.α) ⊕ S.inputs.α))
    (along w fun k => ((a.diagram s).r k).G) :=
  presentChart a s w e (fun j => shift (σ j) * select phLabels) (select id) oppositeMatrix _
    (fun j => shift_select_injective phLabels_injective (σ j))
    (fun _ => mv_select_injective Function.injective_id) (fun _ => oppositeMatrix_injective)
    (fun j => ((a.view (w j)).registers s (origin h d)).ph)
    (fun j => ((a.view (w j)).registers s (origin h d)).opposite.range) (fun _ => rfl)
    (fun j v i => by
      refine (Central.ph_origin (a.view (w j)) s _ i).trans ?_
      rw [(e j).poly_origin (hc j),
        ((Units.isUnit _).pow _).mul_right_eq_zero,
        shift_select_range (σ j) phLabels_injective fun l => ⟨.inl l, rfl⟩]
      refine ⟨fun hv => ⟨fun b hb => ?_, exists_select_id i⟩, fun hv => hv.1 _ ?_⟩
      · rcases b with μ | z
        · by_cases hμ : μ = origin h d
          · subst hμ; exact hv
          · exact absurd rfl (hb (.inr (.inl ⟨μ, hμ⟩)))
        · exact absurd rfl (hb (.inr (.inr z)))
      · rintro (_ | ⟨μ, hμ⟩ | _) hk <;> cases hk; exact hμ rfl)
    (fun j y => by
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, mv_opposite x⟩
      · rintro ⟨x, hx⟩
        rw [mv_opposite] at hx
        exact ⟨x, ((S.shortLabels _).injective hx)⟩)

end Rows

section Complex

variable {S : Shape} {K : Region} {h d R : ℕ} {L : FI} {c : Central S K h d}
  (e : Presentation c L R) {Ds DI Dh : Type} [Fintype Ds] [Fintype DI] [Fintype Dh]

theorem mulVec_intCast {m n : Type} [Fintype n] (A : Matrix m n ℤ) (x : n → ℂ) :
    A.map (Int.cast : ℤ → ℂ) *ᵥ x = mv A x := by
  rw [← mv_eq_mulVec]
  exact mv_intCast (R := ℂ) A x

theorem vector_eq (z : L.α → ℂ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ)
    (I : S.equations.α → ℂ) (C : ℂ) (X N : S.inputs.α → ℂ) (O : S.output.α → ℂ) :
    e.vector z P D I C X N O = Sum.elim (Sum.elim (mv e.matrix (Sum.elim z (Sum.elim P D))) I)
      (Sum.elim (fun _ => C) (Sum.elim X (Sum.elim N O))) := by
  rw [← mulVec_intCast]
  rfl

/-- The action of `presentMatrix` in any coefficients. -/
theorem mv_presentMatrix {M : Type} [AddCommGroup M] (Es : Matrix (Source L h d R) Ds ℤ)
    (EI : Matrix S.equations.α DI ℤ) (Eh : Matrix S.shared.α Dh ℤ) (x : (Ds ⊕ DI) ⊕ Dh → M) :
    mv (presentMatrix e Es EI Eh) x = Sum.elim (Sum.elim
      (mv e.matrix (mv Es fun i => x (.inl (.inl i)))) (mv EI fun i => x (.inl (.inr i))))
      (mv Eh fun i => x (.inr i)) := by
  funext t
  rcases t with (t | t) | t
  · change _ = mv e.matrix _ t
    rw [← mul_mv]
    simp [presentMatrix, mv_apply, Fintype.sum_sum_type]
  · change _ = mv EI _ t
    simp [presentMatrix, mv_apply, Fintype.sum_sum_type]
  · change _ = mv Eh _ t
    simp [presentMatrix, mv_apply, Fintype.sum_sum_type]

theorem shared_split {M : Type} (y : S.shared.α → M) :
    y = Sum.elim (fun _ => y (.inl ())) (Sum.elim (fun i => y (.inr (.inl i)))
      (Sum.elim (fun i => y (.inr (.inr (.inl i)))) fun o => y (.inr (.inr (.inr o))))) := by
  funext t
  rcases t with u | i | i | o <;> rfl

theorem source_split {M : Type} (v : Source L h d R → M) :
    v = Sum.elim (fun l => v (.inl l))
      (Sum.elim (fun μ => v (.inr (.inl μ))) fun z => v (.inr (.inr z))) := by
  funext t
  rcases t with l | μ | z <;> rfl

/-- The complex range of a presented chart is the set of central
vectors whose three blocks lie in the ranges of the three integral
blocks. -/
theorem presentMatrix_range (Es : Matrix (Source L h d R) Ds ℤ) (EI : Matrix S.equations.α DI ℤ)
    (Eh : Matrix S.shared.α Dh ℤ) (y : S.extra.α ⊕ S.shared.α → ℂ) :
    (∃ x, (presentMatrix e Es EI Eh).map (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔
      ∃ z P D I C X N O, (∃ x, mv (R := ℤ) Es x = Sum.elim z (Sum.elim P D)) ∧
        (∃ x, mv (R := ℤ) EI x = I) ∧
        (∃ x, mv (R := ℤ) Eh x = Sum.elim (fun _ => C) (Sum.elim X (Sum.elim N O))) ∧
        y = e.vector z P D I C X N O := by
  simp_rw [mulVec_intCast, mv_presentMatrix, vector_eq]
  constructor
  · rintro ⟨x, rfl⟩
    set v := mv Es fun i => x (.inl (.inl i))
    set u := mv Eh fun i => x (.inr i)
    refine ⟨fun l => v (.inl l), fun μ => v (.inr (.inl μ)), fun z => v (.inr (.inr z)),
      mv EI fun i => x (.inl (.inr i)),
      u (.inl ()), fun i => u (.inr (.inl i)), fun i => u (.inr (.inr (.inl i))),
      fun o => u (.inr (.inr (.inr o))), ⟨_, source_split v⟩, ⟨fun i => x (.inl (.inr i)), rfl⟩,
      ⟨_, shared_split u⟩, ?_⟩
    rw [← source_split v, ← shared_split u]
    rfl
  · rintro ⟨z, P, D, I, C, X, N, O, ⟨xs, hs⟩, ⟨xI, hI⟩, ⟨xh, hh⟩, rfl⟩
    refine ⟨Sum.elim (Sum.elim xs xI) xh, ?_⟩
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hs, hI, hh]
    rfl

/-- Injectivity on the complex parameters. -/
theorem presentMatrix_injective {Es : Matrix (Source L h d R) Ds ℤ}
    {EI : Matrix S.equations.α DI ℤ} {Eh : Matrix S.shared.α Dh ℤ}
    (hs : Function.Injective (mv (R := ℤ) Es : (Ds → ℂ) → _))
    (hI : Function.Injective (mv (R := ℤ) EI : (DI → ℂ) → _))
    (hh : Function.Injective (mv (R := ℤ) Eh : (Dh → ℂ) → _)) :
    Function.Injective ((presentMatrix e Es EI Eh).map (Int.cast : ℤ → ℂ)).mulVec := by
  intro x y hxy
  simp only [mulVec_intCast, mv_presentMatrix] at hxy
  have h1 := congrFun hxy
  have e1 : mv Es (fun i => x (.inl (.inl i))) = mv Es fun i => y (.inl (.inl i)) := by
    apply e.independent
    rw [mulVec_intCast, mulVec_intCast]
    exact funext fun t => h1 (.inl (.inl t))
  have e2 : mv EI (fun i => x (.inl (.inr i))) = mv EI fun i => y (.inl (.inr i)) :=
    funext fun t => h1 (.inl (.inr t))
  have e3 : mv Eh (fun i => x (.inr i)) = mv Eh fun i => y (.inr i) :=
    funext fun t => h1 (.inr t)
  funext t
  rcases t with (t | t) | t
  · exact congrFun (hs e1) t
  · exact congrFun (hI e2) t
  · exact congrFun (hh e3) t

end Complex

section Opposite

variable {S : Shape}

theorem oppositeMatrix_injective' {M : Type} [AddCommGroup M] :
    Function.Injective (mv (R := ℤ) (oppositeMatrix (S := S)) : (S.inputs.α → M) → _) := by
  intro x y hxy
  rw [mv_opposite_elim, mv_opposite_elim] at hxy
  exact funext fun i => congrFun hxy (.inr (.inl i))

end Opposite

section RowRanges

open DigitBlocks

variable {S : Shape} {K : Region} {h d R : ℕ} {L : FI} {c : Central S K h d}
  (e : Presentation c L R) (σ : Request h d ⊕ Coeff h d R → L.α → ℤ)

theorem source_id {M : Type} [AddCommGroup M] (v : Source L h d R → M) :
    ∃ x, mv (R := ℤ) (shift σ * select (id : Source L h d R → Source L h d R)) x = v :=
  (shift_select_range σ Function.injective_id (fun l => ⟨.inl l, rfl⟩) v).2
    fun b hb => absurd rfl (hb (.inr b))

theorem source_last {M : Type} [AddCommGroup M] (z : L.α → M) (P : Request h d → M)
    (D : Coeff h d R → M) :
    (∃ x, mv (R := ℤ) (shift σ * select (lastLabels (L := L) (h := h) (d := d) (R := R))) x =
      Sum.elim z (Sum.elim P D)) ↔ P = 0 := by
  rw [shift_select_range σ lastLabels_injective fun l => ⟨.inl l, rfl⟩]
  constructor
  · intro hv
    funext μ
    exact hv (.inl μ) (by rintro (_ | _) hk <;> cases hk)
  · rintro rfl (μ | z') hb
    · rfl
    · exact absurd rfl (hb (.inr z'))

theorem source_ph {M : Type} [AddCommGroup M] (z : L.α → M) (P : Request h d → M)
    (D : Coeff h d R → M) :
    (∃ x, mv (R := ℤ) (shift σ * select (phLabels (L := L) (h := h) (d := d) (R := R))) x =
      Sum.elim z (Sum.elim P D)) ↔ P (origin h d) = 0 := by
  rw [shift_select_range σ phLabels_injective fun l => ⟨.inl l, rfl⟩]
  constructor
  · intro hv
    exact hv (.inl (origin h d)) (by rintro (_ | ⟨μ, hμ⟩ | _) hk <;> cases hk; exact hμ rfl)
  · rintro h0 (μ | z') hb
    · by_cases hμ : μ = origin h d
      · subst hμ; exact h0
      · exact absurd rfl (hb (.inr (.inl ⟨μ, hμ⟩)))
    · exact absurd rfl (hb (.inr (.inr z')))

theorem shared_empty {M : Type} [AddCommGroup M] (C : M) (X N : S.inputs.α → M)
    (O : S.output.α → M) :
    (∃ x, mv (R := ℤ) (select (Empty.elim : Empty → S.shared.α)) x =
      Sum.elim (fun _ => C) (Sum.elim X (Sum.elim N O))) ↔ C = 0 ∧ X = 0 ∧ N = 0 ∧ O = 0 := by
  refine (exists_select_empty (T := S.shared.α) _).trans ?_
  constructor
  · intro hv
    exact ⟨congrFun hv (.inl ()), funext fun i => congrFun hv (.inr (.inl i)),
      funext fun i => congrFun hv (.inr (.inr (.inl i))),
      funext fun o => congrFun hv (.inr (.inr (.inr o)))⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    funext t
    rcases t with _ | _ | _ | _ <;> rfl

theorem shared_c {M : Type} [AddCommGroup M] (C : M) (X N : S.inputs.α → M)
    (O : S.output.α → M) :
    (∃ x, mv (R := ℤ) (select (cLabels (S := S))) x =
      Sum.elim (fun _ => C) (Sum.elim X (Sum.elim N O))) ↔ X = 0 ∧ N = 0 ∧ O = 0 := by
  refine (exists_select_iff cLabels_injective _).trans ?_
  constructor
  · intro hv
    exact ⟨funext fun i => hv (.inr (.inl i)) (fun _ h => by cases h),
      funext fun i => hv (.inr (.inr (.inl i))) (fun _ h => by cases h),
      funext fun o => hv (.inr (.inr (.inr o))) (fun _ h => by cases h)⟩
  · rintro ⟨rfl, rfl, rfl⟩ t ht
    rcases t with u | _ | _ | _
    · exact absurd rfl (ht u)
    all_goals rfl

theorem shared_opposite {M : Type} [AddCommGroup M] (C : M) (X N : S.inputs.α → M)
    (O : S.output.α → M) :
    (∃ x, mv (R := ℤ) (oppositeMatrix (S := S)) x =
      Sum.elim (fun _ => C) (Sum.elim X (Sum.elim N O))) ↔ C = 0 ∧ N = -X ∧ O = 0 := by
  simp_rw [mv_opposite_elim]
  constructor
  · rintro ⟨x, hx⟩
    have hC := congrFun hx (.inl ())
    have hX : x = X := funext fun i => congrFun hx (.inr (.inl i))
    subst hX
    exact ⟨hC.symm, funext fun i => (congrFun hx (.inr (.inr (.inl i)))).symm,
      funext fun o => (congrFun hx (.inr (.inr (.inr o)))).symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨X, rfl⟩

/-- top: every central vector. -/
theorem top_range (y : S.extra.α ⊕ S.shared.α → ℂ) :
    (∃ x, (presentMatrix e (shift σ * select (id : Source L h d R → Source L h d R))
      (select id) (select id)).map
      (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔ ∃ z P D I C X N O, y = e.vector z P D I C X N O := by
  rw [presentMatrix_range]
  constructor
  · rintro ⟨z, P, D, I, C, X, N, O, -, -, -, rfl⟩
    exact ⟨z, P, D, I, C, X, N, O, rfl⟩
  · rintro ⟨z, P, D, I, C, X, N, O, rfl⟩
    exact ⟨z, P, D, I, C, X, N, O, source_id σ _, exists_select_id _, exists_select_id _, rfl⟩

/-- PI: `U 0`, no scalars. -/
theorem start_range (y : S.extra.α ⊕ S.shared.α → ℂ) :
    (∃ x, (presentMatrix e (shift σ * select (id : Source L h d R → Source L h d R))
      (select id) (select Empty.elim)).map
      (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔ ∃ z P D I, y = e.vector z P D I 0 0 0 0 := by
  rw [presentMatrix_range]
  constructor
  · rintro ⟨z, P, D, I, C, X, N, O, -, -, h, rfl⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := (shared_empty C X N O).1 h
    exact ⟨z, P, D, I, rfl⟩
  · rintro ⟨z, P, D, I, rfl⟩
    exact ⟨z, P, D, I, 0, 0, 0, 0, source_id σ _, exists_select_id _,
      (shared_empty _ _ _ _).2 ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- Equations: `U (s+1)`, `P = 0`, no scalars. -/
theorem last_range (y : S.extra.α ⊕ S.shared.α → ℂ) :
    (∃ x, (presentMatrix e (shift σ * select (lastLabels (L := L) (h := h) (d := d) (R := R)))
      (select id) (select Empty.elim)).map
      (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔ ∃ z D I, y = e.vector z 0 D I 0 0 0 0 := by
  rw [presentMatrix_range]
  constructor
  · rintro ⟨z, P, D, I, C, X, N, O, hs, -, h, rfl⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := (shared_empty C X N O).1 h
    obtain rfl := (source_last σ z P D).1 hs
    exact ⟨z, D, I, rfl⟩
  · rintro ⟨z, D, I, rfl⟩
    exact ⟨z, 0, D, I, 0, 0, 0, 0, (source_last σ z 0 D).2 rfl, exists_select_id _,
      (shared_empty _ _ _ _).2 ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

theorem constant_iff {M : Type} [AddCommGroup M] (P : Request h d → M) :
    (∀ μ, μ ≠ origin h d → P μ = 0) ↔ ∃ t, P = Pi.single (origin h d) t := by
  constructor
  · intro hP
    refine ⟨P (origin h d), funext fun μ => ?_⟩
    by_cases hμ : μ = origin h d
    · subst hμ; simp
    · simp [hμ, hP μ hμ]
  · rintro ⟨t, rfl⟩ μ hμ
    simp [hμ]

/-- pc: constant `P`, no equations, no scalars. -/
theorem pc_range (y : S.extra.α ⊕ S.shared.α → ℂ) :
    (∃ x, (presentMatrix e (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
      (select Empty.elim)
      (select Empty.elim)).map (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔
      ∃ z t D, y = e.vector z (Pi.single (origin h d) t) D 0 0 0 0 0 := by
  rw [presentMatrix_range]
  constructor
  · rintro ⟨z, P, D, I, C, X, N, O, hs, hI, h, rfl⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := (shared_empty C X N O).1 h
    obtain rfl := (exists_select_empty I).1 hI
    obtain ⟨t, rfl⟩ := (constant_iff P).1 ((pc_source σ _).1 hs)
    exact ⟨z, t, D, rfl⟩
  · rintro ⟨z, t, D, rfl⟩
    exact ⟨z, _, D, 0, 0, 0, 0, 0, (pc_source σ _).2 ((constant_iff _).2 ⟨t, rfl⟩),
      (exists_select_empty _).2 rfl, (shared_empty _ _ _ _).2 ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- pcC: constant `P`, no equations, `C` free. -/
theorem pcC_range (y : S.extra.α ⊕ S.shared.α → ℂ) :
    (∃ x, (presentMatrix e (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
      (select Empty.elim)
      (select cLabels)).map (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔
      ∃ z t D C, y = e.vector z (Pi.single (origin h d) t) D 0 C 0 0 0 := by
  rw [presentMatrix_range]
  constructor
  · rintro ⟨z, P, D, I, C, X, N, O, hs, hI, h, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := (shared_c C X N O).1 h
    obtain rfl := (exists_select_empty I).1 hI
    obtain ⟨t, rfl⟩ := (constant_iff P).1 ((pc_source σ _).1 hs)
    exact ⟨z, t, D, C, rfl⟩
  · rintro ⟨z, t, D, C, rfl⟩
    exact ⟨z, _, D, 0, C, 0, 0, 0, (pc_source σ _).2 ((constant_iff _).2 ⟨t, rfl⟩),
      (exists_select_empty _).2 rfl, (shared_c _ _ _ _).2 ⟨rfl, rfl, rfl⟩, rfl⟩

/-- G on the arc: `P(0) = 0` and `N = -X`. -/
theorem ph_range (y : S.extra.α ⊕ S.shared.α → ℂ) :
    (∃ x, (presentMatrix e (shift σ * select (phLabels (L := L) (h := h) (d := d) (R := R)))
      (select id) oppositeMatrix).map
      (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔
      ∃ z P D I X, P (origin h d) = 0 ∧ y = e.vector z P D I 0 X (-X) 0 := by
  rw [presentMatrix_range]
  constructor
  · rintro ⟨z, P, D, I, C, X, N, O, hs, -, h, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := (shared_opposite C X N O).1 h
    exact ⟨z, P, D, I, X, (source_ph σ z P D).1 hs, rfl⟩
  · rintro ⟨z, P, D, I, X, hP, rfl⟩
    exact ⟨z, P, D, I, 0, X, -X, 0, (source_ph σ z P D).2 hP, exists_select_id _,
      (shared_opposite _ _ _ _).2 ⟨rfl, rfl, rfl⟩, rfl⟩

/-- Complex injectivity of the six presented charts. -/
theorem top_injective : Function.Injective ((presentMatrix e
    (shift σ * select (id : Source L h d R → Source L h d R)) (select id)
    (select (id : S.shared.α → S.shared.α))).map (Int.cast : ℤ → ℂ)).mulVec :=
  presentMatrix_injective e (shift_select_injective Function.injective_id σ)
    (mv_select_injective Function.injective_id) (mv_select_injective Function.injective_id)

theorem start_injective : Function.Injective ((presentMatrix e
    (shift σ * select (id : Source L h d R → Source L h d R)) (select id)
    (select (Empty.elim : Empty → S.shared.α))).map (Int.cast : ℤ → ℂ)).mulVec :=
  presentMatrix_injective e (shift_select_injective Function.injective_id σ)
    (mv_select_injective Function.injective_id) (mv_select_injective fun x => x.elim)

theorem last_injective : Function.Injective ((presentMatrix e
    (shift σ * select (lastLabels (L := L) (h := h) (d := d) (R := R))) (select id)
    (select (Empty.elim : Empty → S.shared.α))).map (Int.cast : ℤ → ℂ)).mulVec :=
  presentMatrix_injective e (shift_select_injective lastLabels_injective σ)
    (mv_select_injective Function.injective_id) (mv_select_injective fun x => x.elim)

theorem pc_injective : Function.Injective ((presentMatrix e
    (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
    (select (Empty.elim : Empty → S.equations.α))
    (select (Empty.elim : Empty → S.shared.α))).map (Int.cast : ℤ → ℂ)).mulVec :=
  presentMatrix_injective e (shift_select_injective pcLabels_injective σ)
    (mv_select_injective fun x => x.elim) (mv_select_injective fun x => x.elim)

theorem pcC_injective : Function.Injective ((presentMatrix e
    (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
    (select (Empty.elim : Empty → S.equations.α))
    (select (cLabels (S := S)))).map (Int.cast : ℤ → ℂ)).mulVec :=
  presentMatrix_injective e (shift_select_injective pcLabels_injective σ)
    (mv_select_injective fun x => x.elim) (mv_select_injective cLabels_injective)

theorem ph_injective : Function.Injective ((presentMatrix e
    (shift σ * select (phLabels (L := L) (h := h) (d := d) (R := R))) (select id)
    (oppositeMatrix (S := S))).map (Int.cast : ℤ → ℂ)).mulVec :=
  presentMatrix_injective e (shift_select_injective phLabels_injective σ)
    (mv_select_injective Function.injective_id) oppositeMatrix_injective'

end RowRanges

section Bound

variable {S : Shape} {K : Region} {h d R : ℕ} {L : FI} {c : Central S K h d}

theorem abs_select_le {T D : Type} [DecidableEq T] (σ : D → T) (t : T) (j : D) :
    |(select σ t j : ℝ)| ≤ 1 := by
  unfold select
  split_ifs <;> simp

theorem abs_opposite_le (t : S.shared.α) (j : S.inputs.α) :
    |(oppositeMatrix (S := S) t j : ℝ)| ≤ 1 := by
  rcases t with _ | i | i | _
  · simp [show oppositeMatrix (S := S) (Sum.inl _) j = 0 from rfl]
  · change |((if i = j then 1 else 0 : ℤ) : ℝ)| ≤ 1
    split_ifs <;> simp
  · change |((if i = j then -1 else 0 : ℤ) : ℝ)| ≤ 1
    split_ifs <;> simp
  · simp [show oppositeMatrix (S := S) (Sum.inr (Sum.inr (Sum.inr _))) j = 0 from rfl]

theorem abs_matrix_mul_le {m n p : Type} [Fintype n] (A : Matrix m n ℤ) (B : Matrix n p ℤ)
    {a b : ℝ} (ha : ∀ i k, |(A i k : ℝ)| ≤ a) (hb : ∀ k j, |(B k j : ℝ)| ≤ b) (i : m) (j : p) :
    |((A * B) i j : ℝ)| ≤ Fintype.card n * (a * b) := by
  rw [Matrix.mul_apply, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Int.cast_mul, abs_mul]
  exact mul_le_mul (ha i k) (hb k j) (abs_nonneg _) ((abs_nonneg _).trans (ha i k))

theorem abs_shift_le (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) {C : ℝ} (hC0 : 0 ≤ C)
    (hσ : ∀ b l, |(σ b l : ℝ)| ≤ C) (i j : Source L h d R) :
    |(shift σ i j : ℝ)| ≤ 1 + C := by
  rw [shift, Matrix.add_apply, Int.cast_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Matrix.one_apply]
    split_ifs <;> simp
  · rcases i with l | b
    · rcases j with l' | b
      · simpa [shiftPart] using hC0
      · exact hσ b l
    · simpa [shiftPart_inr] using hC0

/-- One bound on a presented chart from bounds on the presentation
and on the shift. -/
theorem presentMatrix_bound (e : Presentation c L R) {Ds DI Dh : Type} [Fintype Ds]
    [Fintype DI] [Fintype Dh] (σ : Request h d ⊕ Coeff h d R → L.α → ℤ)
    (τ : Ds → Source L h d R) {EI : Matrix S.equations.α DI ℤ} {Eh : Matrix S.shared.α Dh ℤ}
    (hI : ∀ t j, |(EI t j : ℝ)| ≤ 1) (hh : ∀ t j, |(Eh t j : ℝ)| ≤ 1) {C : ℝ} (hC0 : 0 ≤ C)
    (hM : ∀ t k, |(e.matrix t k : ℝ)| ≤ C) (hσ : ∀ b l, |(σ b l : ℝ)| ≤ C)
    (t : S.extra.α ⊕ S.shared.α) (j : (Ds ⊕ DI) ⊕ Dh) :
    |(presentMatrix e (shift σ * select τ) EI Eh t j : ℝ)| ≤
      1 + Fintype.card (Source L h d R) *
        (C * (Fintype.card (Source L h d R) * ((1 + C) * 1))) := by
  have hB : 0 ≤ Fintype.card (Source L h d R) * (C * (Fintype.card (Source L h d R) *
      ((1 + C) * 1))) := by positivity
  rcases t with (t | t) | t <;> rcases j with (j | j) | j
  · exact (abs_matrix_mul_le _ _ hM (abs_matrix_mul_le _ _ (abs_shift_le σ hC0 hσ)
      (abs_select_le τ)) t j).trans (le_add_of_nonneg_left zero_le_one)
  all_goals first
    | exact (hI _ _).trans (le_add_of_nonneg_right hB)
    | exact (hh _ _).trans (le_add_of_nonneg_right hB)
    | (change |((0 : ℤ) : ℝ)| ≤ _; simp only [Int.cast_zero, abs_zero]; positivity)

/-- The presented charts of the common side have one bound on an
event, from `Presentations.bounded`. -/
theorem Presentations.main_bound {f : Frame S h d} {w : ℕ → ℕ} (p : Presentations f w R)
    {l : Filter ℕ} (hp : p.bounded l) {Ds DI Dh : Type} [Fintype Ds] [Fintype DI] [Fintype Dh]
    (τ : Ds → Source p.left h d R) {EI : Matrix S.equations.α DI ℤ}
    {Eh : Matrix S.shared.α Dh ℤ} (hI : ∀ t j, |(EI t j : ℝ)| ≤ 1)
    (hh : ∀ t j, |(Eh t j : ℝ)| ≤ 1) :
    ∃ B : ℝ, ∀ᶠ i in l, ∀ t j,
      |(presentMatrix (p.main i) (shift (p.mainShift i) * select τ) EI Eh t j : ℝ)| ≤ B := by
  obtain ⟨C, hC⟩ := hp
  refine ⟨_, hC.mono fun i hi t j => presentMatrix_bound _ _ τ hI hh (le_max_right C 0)
    (fun t k => (hi.1 t k).trans (le_max_left _ _))
    (fun b l => (hi.2.2.1 b l).trans (le_max_left _ _)) t j⟩

/-- The same on the arc. -/
theorem Presentations.arc_bound {f : Frame S h d} {w : ℕ → ℕ} (p : Presentations f w R)
    {l : Filter ℕ} (hp : p.bounded l) {Ds DI Dh : Type} [Fintype Ds] [Fintype DI] [Fintype Dh]
    (τ : Ds → Source p.right h d R) {EI : Matrix S.equations.α DI ℤ}
    {Eh : Matrix S.shared.α Dh ℤ} (hI : ∀ t j, |(EI t j : ℝ)| ≤ 1)
    (hh : ∀ t j, |(Eh t j : ℝ)| ≤ 1) :
    ∃ B : ℝ, ∀ᶠ i in l, ∀ t j,
      |(presentMatrix (p.arc i) (shift (p.arcShift i) * select τ) EI Eh t j : ℝ)| ≤ B := by
  obtain ⟨C, hC⟩ := hp
  refine ⟨_, hC.mono fun i hi t j => presentMatrix_bound _ _ τ hI hh (le_max_right C 0)
    (fun t k => (hi.2.1 t k).trans (le_max_left _ _))
    (fun b l => (hi.2.2.2 b l).trans (le_max_left _ _)) t j⟩

end Bound

end
end SectionConjecture.LogBound.JointPlan.Centres
