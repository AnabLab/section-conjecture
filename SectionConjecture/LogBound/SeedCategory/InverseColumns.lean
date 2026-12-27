import SectionConjecture.LogBound.SeedCategory.PivotKernel
import SectionConjecture.LogBound.SeedCategory.StepColumns
import SectionConjecture.LogBound.SeedCategory.StratumTransfer
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Preimages of steps on each rank stratum

For #2721. A pullback is the first projection of the kernel of [f,−A].
The kernel columns are chosen among finitely many polynomial matrices.
The choice only tests vanishing of coefficients, including where the rank drops.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot

open PowerSeries Matrix
open scoped LaurentSeries
open _root_.OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

variable {R m n r : Type} [CommRing R] [Fintype m] [Fintype n] [Fintype r]

omit [Fintype m] in
private theorem range_pull {K : Type} [Field K] (f : Matrix m n K) (C : Matrix m r K)
    (B : Matrix (n ⊕ r) (n ⊕ r) K)
    (h : LinearMap.range B.mulVecLin = LinearMap.ker (fromCols f (-C)).mulVecLin) :
    (LinearMap.range C.mulVecLin).comap f.mulVecLin =
      LinearMap.range (B.submatrix Sum.inl id).mulVecLin := by
  have eq (v : n ⊕ r → K) : (B.submatrix Sum.inl id).mulVec v = B.mulVec v ∘ Sum.inl := rfl
  ext v
  change (∃ y, C.mulVec y = f.mulVec v) ↔ ∃ z, (B.submatrix Sum.inl id).mulVec z = v
  constructor
  · rintro ⟨y, hy⟩
    have hv : Sum.elim v y ∈ LinearMap.ker (fromCols f (-C)).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, fromCols_mulVec_sumElim, neg_mulVec, hy, add_neg_cancel]
    rw [← h] at hv
    obtain ⟨z, hz⟩ := hv
    refine ⟨z, ?_⟩
    rw [eq, ← mulVecLin_apply, hz]
    rfl
  · rintro ⟨z, rfl⟩
    have hz : B.mulVec z ∈ LinearMap.range B.mulVecLin := ⟨z, rfl⟩
    rw [h, LinearMap.mem_ker, mulVecLin_apply, fromCols_mulVec, neg_mulVec,
      ← sub_eq_add_neg, sub_eq_zero] at hz
    exact ⟨B.mulVec z ∘ Sum.inr, hz.symm⟩

private def augment (f : Matrix m n R) (A : Matrix m r R⟦X⟧) :=
  fromCols (f.map (algebraMap R R⟦X⟧)) (-A)

omit [Fintype m] [Fintype n] [Fintype r] in
private theorem spec_augment {L : Type} [Field L] (φ : R →+* L)
    (f : Matrix m n R) (A : Matrix m r R⟦X⟧) :
    spec φ (augment f A) = fromCols (castL (f.map φ)) (-(spec φ A)) := by
  refine Matrix.ext fun i j => ?_
  cases j with
  | inl t =>
    change ((PowerSeries.map φ (algebraMap R R⟦X⟧ (f i t)) : L⟦X⟧) : L⸨X⸩) =
      algebraMap L L⸨X⸩ (φ (f i t))
    rw [PowerSeries.algebraMap_eq, PowerSeries.map_C, ← PowerSeries.algebraMap_eq]
    exact IsScalarTower.algebraMap_apply L L⟦X⟧ L⸨X⸩ _ |>.symm
  | inr t =>
    let σ := (algebraMap L⟦X⟧ L⸨X⸩).comp (PowerSeries.map φ)
    exact map_neg σ (A i t)

omit [Fintype m] [Fintype r] in
private theorem map_kernel [DecidableEq r] {T : Type} [CommRing T] (σ : R →+* T)
    (A : Matrix m r R) {k : ℕ} (I : Fin k → m) (J : Fin k → r) :
    (kernelColumns A I J).map σ = kernelColumns (A.map σ) I J := by
  unfold kernelColumns
  have h (D E : Matrix r r R) : (D - E).map σ = D.map σ - E.map σ :=
    Matrix.ext fun _ _ => map_sub σ _ _
  have h' (d : R) : (d • (1 : Matrix r r R)).map σ = σ d • (1 : Matrix r r T) := by
    rw [Matrix.map_smul' _ _ _ (map_mul σ), Matrix.map_one _ σ.map_zero σ.map_one]
  have ha : (A.submatrix I J).adjugate.map σ = ((A.submatrix I J).map σ).adjugate :=
    σ.map_adjugate _
  rw [h, h', map_minor, Matrix.map_mul, Matrix.map_mul, ha]
  simp only [← Matrix.submatrix_map, Matrix.map_one _ σ.map_zero σ.map_one]

private theorem kernel_at [DecidableEq r] {L : Type} [Field L] (φ : R →+* L)
    (A : Matrix m r R⟦X⟧) {k ν : ℕ} (I : Fin k → m) (J : Fin k → r)
    (h : OnStratum A φ k ν I J) :
    LinearMap.range (spec φ (kernelColumns A I J)).mulVecLin =
      LinearMap.ker (spec φ A).mulVecLin := by
  let σ := (algebraMap L⟦X⟧ L⸨X⸩).comp (PowerSeries.map φ)
  change LinearMap.range ((kernelColumns A I J).map σ).mulVecLin =
    LinearMap.ker (A.map σ).mulVecLin
  rw [map_kernel]
  apply range_kernelColumns
  · rw [← map_minor]
    have hinj : Function.Injective (algebraMap L⟦X⟧ L⸨X⸩) := HahnSeries.ofPowerSeries_injective
    rw [RingHom.comp_apply, map_ne_zero_iff _ hinj]
    intro he
    apply h.pivot
    rw [← coeff_map, he, map_zero]
  · intro I' J'
    rw [← map_minor, RingHom.comp_apply, h.rank, map_zero]

private theorem transfer_tests {K L : Type} [Field K] [Field L] (φ : R →+* K) (ψ : R →+* L)
    {A : Matrix m r R⟦X⟧} {k ν N : ℕ} {I : Fin k → m} {J : Fin k → r}
    (h : Tests N A φ k ν I J) (e : ∀ v ∈ coeffSet A N, ψ v = 0 ↔ φ v = 0) :
    Tests N A ψ k ν I J := by
  have hk : k ≤ Fintype.card m := h.size.trans (min_le_left _ _)
  refine ⟨h.size, h.order, ?_, ?_, ?_⟩
  · intro U V t ht
    exact (e _ (coeff_mem_coeffSet A U V (by omega) ht)).mpr (h.rank U V t ht)
  · intro U V t ht
    exact (e _ (coeff_mem_coeffSet A U V (by omega) (ht.le.trans h.order))).mpr (h.low U V t ht)
  · exact fun hz => h.pivot ((e _ (coeff_mem_coeffSet A I J (by omega) h.order)).mp hz)


private theorem pull_at [DecidableEq (n ⊕ r)] {L : Type} [Field L] (φ : R →+* L)
    (f : Matrix m n R) (A : Matrix m r R⟦X⟧) {k ν : ℕ}
    (I : Fin k → m) (J : Fin k → n ⊕ r)
    (h : OnStratum (augment f A) φ k ν I J) :
    (LinearMap.range (spec φ A).mulVecLin).comap (castL (f.map φ)).mulVecLin =
      LinearMap.range (spec φ
        ((kernelColumns (augment f A) I J).submatrix Sum.inl id)).mulVecLin := by
  have hk := kernel_at φ (augment f A) I J h
  rw [spec_augment] at hk
  exact range_pull (castL (f.map φ)) (spec φ A)
    (spec φ (kernelColumns (augment f A) I J)) hk

private abbrev PivotChoices (m r : Type) [Fintype m] :=
  Σ k : Fin (Fintype.card m + 1), (Fin (k : ℕ) → m) × (Fin (k : ℕ) → r)

private def pullMatrix [DecidableEq (n ⊕ r)] (f : Matrix m n R)
    (A : Matrix m r R⟦X⟧) (b : PivotChoices m (n ⊕ r)) : Matrix n (n ⊕ r) R⟦X⟧ :=
  (kernelColumns (augment f A) b.2.1 b.2.2).submatrix Sum.inl id

private theorem pull_choices [DecidableEq (n ⊕ r)] [IsNoetherianRing R]
    (f : Matrix m n R) (A : Matrix m r R⟦X⟧) :
    ∃ S : Set R, S.Finite ∧ ∀ {L : Type} [Field L] (φ : R →+* L),
      ∃ b : PivotChoices m (n ⊕ r), ∀ {K : Type} [Field K] (ψ : R →+* K),
        (∀ u ∈ S, ψ u = 0 ↔ φ u = 0) →
        (LinearMap.range (spec ψ A).mulVecLin).comap (castL (f.map ψ)).mulVecLin =
        LinearMap.range (spec ψ (pullMatrix f A b)).mulVecLin := by
  let T := augment f A
  obtain ⟨N, hN⟩ := exists_stratum T
  refine ⟨coeffSet T N, coeffSet_finite _ _, ?_⟩
  intro L _ φ
  obtain ⟨k, ν, I, J, hφ⟩ := (hN φ).1
  have ht := ((hN φ).2 k ν I J).mp hφ
  have hk : k ≤ Fintype.card m := ht.size.trans (min_le_left _ _)
  refine ⟨⟨⟨k, Nat.lt_succ_of_le hk⟩, I, J⟩, ?_⟩
  intro K _ ψ he
  exact pull_at ψ f A I J (((hN ψ).2 k ν I J).mpr (transfer_tests φ ψ ht he))

/-- Preimage at a comap node. In particular a rank drop does not require omitting
the corresponding centre from the list. -/
theorem HasColumns.comap [IsNoetherianRing R] {F : FlagFamily R m} {j : ℤ}
    (h : HasColumns F j) (f : Matrix m n R) :
    HasColumns (fun _ _ φ => ModuleFlag.comap (castL (f.map φ)) (F _ φ)) j := by
  classical
  obtain ⟨r, ι, fr, fi, A, S, hS, cols⟩ := h
  choose T hT hchoice using fun a => pull_choices f (A a)
  refine ⟨n ⊕ r, ι × PivotChoices m (n ⊕ r), inferInstance, inferInstance,
    fun p => pullMatrix f (A p.1) p.2,
    S ∪ ⋃ a, T a, hS.union (Set.finite_iUnion hT), ?_⟩
  intro L _ φ
  obtain ⟨a, ha⟩ := cols φ
  obtain ⟨b, hb⟩ := hchoice a φ
  refine ⟨(a,b), ?_⟩
  intro K _ ψ he
  change (F K ψ j).comap (castL (f.map ψ)).mulVecLin = _
  rw [ha ψ (fun u hu => he u (.inl hu))]
  exact hb ψ (fun u hu => he u (.inr (Set.mem_iUnion.mpr ⟨a, hu⟩)))

end SectionConjecture.LogBound.SeedCategory.Pivot
