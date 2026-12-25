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
open scoped Alphabet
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

theorem right_apply_c (j : ℕ) (y : ((a.diagram s).r (w j)).B) :
    (a.labels s w).right j y (Sum.inl ()) = y.1 := rfl

theorem right_apply_x (j : ℕ) (y : ((a.diagram s).r (w j)).B) (i : S.inputs.α) :
    (a.labels s w).right j y (Sum.inr (Sum.inl i)) = y.2.1 i := rfl

theorem right_apply_n (j : ℕ) (y : ((a.diagram s).r (w j)).B) (i : S.inputs.α) :
    (a.labels s w).right j y (Sum.inr (Sum.inr (Sum.inl i))) = y.2.2.1 i := rfl

theorem right_apply_o (j : ℕ) (y : ((a.diagram s).r (w j)).B) (i : S.output.α) :
    (a.labels s w).right j y (Sum.inr (Sum.inr (Sum.inr i))) = y.2.2.2 i := rfl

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

theorem mem_cx (j : ℕ) (y : ((a.diagram s).r (w j)).B) :
    y ∈ ((a.diagram s).r (w j)).cx ↔
      ∀ t, (∀ i, cxLabels i ≠ t) → (a.labels s w).right j y t = 0 := by
  simp only [Registers.cx, AddSubgroup.mem_prod, AddSubgroup.mem_top, AddSubgroup.mem_bot,
    true_and]
  constructor
  · intro hy t ht
    rcases t with u | i | i | o
    · exact absurd rfl (ht (Sum.inl u))
    · exact absurd rfl (ht (Sum.inr i))
    · rw [right_apply_n, hy]; rfl
    · rw [right_apply_o, hy]; rfl
  · intro hy
    refine Prod.ext (funext fun i => ?_) (funext fun o => ?_)
    · exact (right_apply_n j y i).symm.trans (hy _ (by rintro (_ | _) h <;> cases h))
    · exact (right_apply_o j y o).symm.trans (hy _ (by rintro (_ | _) h <;> cases h))

theorem mem_c (j : ℕ) (y : ((a.diagram s).r (w j)).B) :
    y ∈ ((a.diagram s).r (w j)).c ↔
      ∀ t, (∀ i, cLabels i ≠ t) → (a.labels s w).right j y t = 0 := by
  simp only [Registers.c, AddSubgroup.mem_prod, AddSubgroup.mem_top, AddSubgroup.mem_bot,
    true_and]
  constructor
  · intro hy t ht
    rcases t with u | i | i | o
    · exact absurd rfl (ht u)
    · rw [right_apply_x, hy]; rfl
    · rw [right_apply_n, hy]; rfl
    · rw [right_apply_o, hy]; rfl
  · intro hy
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun o => ?_))
    · exact (right_apply_x j y i).symm.trans (hy _ (by rintro _ h; cases h))
    · exact (right_apply_n j y i).symm.trans (hy _ (by rintro _ h; cases h))
    · exact (right_apply_o j y o).symm.trans (hy _ (by rintro _ h; cases h))

theorem mem_cxo (j : ℕ) (y : ((a.diagram s).r (w j)).B) :
    y ∈ ((a.diagram s).r (w j)).cxo ↔
      ∀ t, (∀ i, cxoLabels i ≠ t) → (a.labels s w).right j y t = 0 := by
  simp only [Registers.cxo, AddSubgroup.mem_prod, AddSubgroup.mem_top, AddSubgroup.mem_bot,
    true_and, and_true]
  constructor
  · intro hy t ht
    rcases t with u | i | i | o
    · exact absurd rfl (ht (Sum.inl u))
    · exact absurd rfl (ht (Sum.inr (Sum.inl i)))
    · rw [right_apply_n, hy]; rfl
    · exact absurd rfl (ht (Sum.inr (Sum.inr o)))
  · intro hy
    funext i
    exact (right_apply_n j y i).symm.trans (hy _ (by rintro (_ | _ | _) h <;> cases h))

theorem mem_cn (j : ℕ) (y : ((a.diagram s).r (w j)).B) :
    y ∈ ((a.diagram s).r (w j)).cn ↔
      ∀ t, (∀ i, cnLabels i ≠ t) → (a.labels s w).right j y t = 0 := by
  simp only [Registers.cn, AddSubgroup.mem_prod, AddSubgroup.mem_top, AddSubgroup.mem_bot,
    true_and]
  constructor
  · intro hy t ht
    rcases t with u | i | i | o
    · exact absurd rfl (ht (Sum.inl u))
    · rw [right_apply_x, hy.1]; rfl
    · exact absurd rfl (ht (Sum.inr i))
    · rw [right_apply_o, hy.2]; rfl
  · intro hy
    refine ⟨funext fun i => ?_, funext fun o => ?_⟩
    · exact (right_apply_x j y i).symm.trans (hy _ (by rintro (_ | _) h <;> cases h))
    · exact (right_apply_o j y o).symm.trans (hy _ (by rintro (_ | _) h <;> cases h))

variable (a s w)

/-- The chart of `cx`: `C` and `X` free. -/
def cxChart : RankTests.Chart (a.labels s w).right (FI.of (Unit ⊕ S.inputs.α))
    (along w fun k => ((a.diagram s).r k).cx) :=
  scalarChart a s w cxLabels cxLabels_injective _ mem_cx

/-- The chart of `c`: only `C`. -/
def cChart : RankTests.Chart (a.labels s w).right (FI.of Unit)
    (along w fun k => ((a.diagram s).r k).c) :=
  scalarChart a s w cLabels cLabels_injective _ mem_c

/-- The chart of `cxo`: `C`, `X` and `O` free. -/
def cxoChart : RankTests.Chart (a.labels s w).right (FI.of (Unit ⊕ S.inputs.α ⊕ S.output.α))
    (along w fun k => ((a.diagram s).r k).cxo) :=
  scalarChart a s w cxoLabels cxoLabels_injective _ mem_cxo

/-- The chart of `cn`: `C` and `N` free. -/
def cnChart : RankTests.Chart (a.labels s w).right (FI.of (Unit ⊕ S.inputs.α))
    (along w fun k => ((a.diagram s).r k).cn) :=
  scalarChart a s w cnLabels cnLabels_injective _ mem_cn

theorem cxChart_F : (cxChart a s w).F = fun _ => select cxLabels := rfl
theorem cChart_F : (cChart a s w).F = fun _ => select cLabels := rfl
theorem cxoChart_F : (cxoChart a s w).F = fun _ => select cxoLabels := rfl
theorem cnChart_F : (cnChart a s w).F = fun _ => select cnLabels := rfl

end Scalar

end
end SectionConjecture.LogBound.JointPlan.Centres
