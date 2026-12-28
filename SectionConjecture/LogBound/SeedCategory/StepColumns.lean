import SectionConjecture.LogBound.SeedCategory.PivotStrata

/-!
# Ordinary columns for a step of a Laurent flag

For #2721 (StandardTree item 1). The family can have different ranks on
different fibres. All the columns and all the coefficients used to choose them
are fixed before specializing. In particular the same columns can be used at
two evaluations agreeing only on the vanishing tests.

The operations below act on the filtration steps of the actual `ModuleFlag`
operations, prior to `sp`. This presentation does not identify the Betti frames
or replace the realization tree for estimates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot

open PowerSeries
open scoped LaurentSeries
open _root_.OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

variable {R m n : Type} [CommRing R]

/-- A Laurent flag evaluated at ring-valued points in fields. -/
abbrev FlagFamily (R n : Type) [CommRing R] :=
  ∀ (L : Type) [Field L], (R →+* L) → ModuleFlag L⸨X⸩ n

/-- A finite set of matrices suffices. Each specialization admits a matrix that
works on its entire pattern of vanishing coefficients, over any target field. -/
def HasColumns (F : FlagFamily R n) (j : ℤ) : Prop :=
  ∃ (r ι : Type) (_ : Fintype r) (_ : Finite ι) (A : ι → Matrix n r R⟦X⟧)
    (S : Set R), S.Finite ∧
    ∀ {L : Type} [Field L] (φ : R →+* L), ∃ a : ι,
      ∀ {K : Type} [Field K] (ψ : R →+* K), (∀ u ∈ S, ψ u = 0 ↔ φ u = 0) →
        F K ψ j = LinearMap.range (spec ψ (A a)).mulVecLin

variable {F : FlagFamily R m} {G : FlagFamily R n} {j : ℤ}

/-- Input with constant choice of columns on the entire parameter space. -/
theorem HasColumns.of_matrix {r : Type} [Fintype r] (A : Matrix m r R⟦X⟧)
    (h : ∀ {K : Type} [Field K] (ψ : R →+* K),
      F K ψ j = LinearMap.range (spec ψ A).mulVecLin) : HasColumns F j :=
  ⟨r, Unit, inferInstance, inferInstance, fun _ => A, ∅, Set.finite_empty,
    fun _ => ⟨(), fun ψ _ => h ψ⟩⟩

/-- Image under the constant-in-the-arc matrix of a map node. -/
theorem HasColumns.map [Fintype m] (h : HasColumns F j) (f : Matrix n m R) :
    HasColumns (fun _ _ φ => ModuleFlag.map (castL (f.map φ)) (F _ φ)) j := by
  obtain ⟨r, ι, fr, fi, A, S, hS, cols⟩ := h
  refine ⟨r, ι, fr, fi, fun a => f.map (algebraMap R R⟦X⟧) * A a, S, hS, ?_⟩
  intro L _ φ
  obtain ⟨a, ha⟩ := cols φ
  refine ⟨a, ?_⟩
  intro K _ ψ he
  change (F K ψ j).map _ = _
  rw [ha ψ he, spec_mul, Matrix.mulVecLin_mul, LinearMap.range_comp]

private theorem spec_blocks {r t : Type} {K : Type} [Field K] (ψ : R →+* K)
    (A : Matrix m r R⟦X⟧) (B : Matrix n t R⟦X⟧) :
    spec ψ (Matrix.fromBlocks A 0 0 B) =
      Matrix.fromBlocks (spec ψ A) 0 0 (spec ψ B) := by
  ext (a | a) (b | b) <;> simp [spec]

private theorem range_blocks {r t : Type} [Fintype r] [Fintype t] {K : Type} [Field K]
    (A : Matrix m r K) (B : Matrix n t K) :
    ((LinearMap.range A.mulVecLin).prod (LinearMap.range B.mulVecLin)).comap
      (_root_.OAI.NumberTheory.Transcendence.Groups.vecSumEquiv m n K).symm.toLinearMap =
      LinearMap.range (Matrix.fromBlocks A 0 0 B).mulVecLin := by
  ext v
  change (∃ x, A.mulVec x = v ∘ Sum.inl) ∧ (∃ y, B.mulVec y = v ∘ Sum.inr) ↔
    ∃ z, (Matrix.fromBlocks A 0 0 B).mulVec z = v
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨Sum.elim x y, ?_⟩
    rw [Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add]
    change Sum.elim (A.mulVec x) (B.mulVec y) = _
    rw [hx, hy]
    funext i
    cases i <;> rfl
  · rintro ⟨z, rfl⟩
    rw [Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add]
    exact ⟨⟨z ∘ Sum.inl, rfl⟩, ⟨z ∘ Sum.inr, rfl⟩⟩

/-- Direct sum with the given order on the two operands. -/
theorem HasColumns.plus (h : HasColumns F j) (h' : HasColumns G j) :
    HasColumns (fun _ _ φ => ModuleFlag.plus (F _ φ) (G _ φ)) j := by
  obtain ⟨r, ι, fr, fi, A, S, hS, cols⟩ := h
  obtain ⟨t, κ, ft, fk, B, T, hT, cols'⟩ := h'
  refine ⟨r ⊕ t, ι × κ, inferInstance, inferInstance,
    fun a => Matrix.fromBlocks (A a.1) 0 0 (B a.2), S ∪ T, hS.union hT, ?_⟩
  intro L _ φ
  obtain ⟨a, ha⟩ := cols φ
  obtain ⟨b, hb⟩ := cols' φ
  refine ⟨(a,b), ?_⟩
  intro K _ ψ he
  change ((F K ψ j).prod (G K ψ j)).comap
    (_root_.OAI.NumberTheory.Transcendence.Groups.vecSumEquiv m n K⸨X⸩).symm.toLinearMap =
    LinearMap.range (spec ψ (Matrix.fromBlocks (A a) 0 0 (B b))).mulVecLin
  rw [ha ψ (fun u h => he u (.inl h)), hb ψ (fun u h => he u (.inr h)),
    spec_blocks, range_blocks]

end SectionConjecture.LogBound.SeedCategory.Pivot
