import SectionConjecture.LogBound.SeedCategory.FiniteSteps
import SectionConjecture.LogBound.SeedCategory.StratumTransfer

/-!
# Finite columns after taking the central value

For #2721 and doubt 2 of #3672. Take the specialization of a Laurent
flag and extend it back as a constant flag in the same formal variable.
This permits the subsequent central maps to reuse the column calculus.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot

open PowerSeries
open _root_.OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
open _root_.OAI.NumberTheory.Transcendence.Groups (vecSpan vecSpan_span_range vecMap vecMap_apply)
open scoped LaurentSeries

/-- The numerators of the pivot vectors as constant series, with zero columns added
so the column type is uniform across strata. -/
private def centralMatrix {R n r : Type} [CommRing R] [Fintype n]
    (A : Matrix n r R⟦X⟧) {k : ℕ} (ν : ℕ) (I : Fin k → n) (J : Fin k → r) :
    Matrix n (Fin (Fintype.card n)) R⟦X⟧ :=
  Matrix.of fun a t =>
    if ht : t.val < k then C (coeff ν (minor A (Function.update I ⟨t.val, ht⟩ a) J)) else 0

/-- Over a chosen pivot stratum, the constant extension of the specialized step
is the column span of the pivot numerators. See [M], lines 4828–4862. -/
private theorem sp_eq_range_central {R n r : Type} [CommRing R] [Fintype n] [Fintype r]
    {L : Type} [Field L] (A : Matrix n r R⟦X⟧) (φ : R →+* L) (G : ModuleFlag L⸨X⸩ n)
    (j : ℤ) (hG : G j = LinearMap.range (spec φ A).mulVecLin)
    {k ν : ℕ} {I : Fin k → n} {J : Fin k → r} (hS : OnStratum A φ k ν I J) :
    G.sp.vecScale (algebraMap L L⸨X⸩) j =
      LinearMap.range (spec φ (centralMatrix A ν I J)).mulVecLin := by
  let ι := algebraMap L L⸨X⸩
  let d := ι (φ (coeff ν (minor A I J)))
  let B := spec φ (centralMatrix A ν I J)
  have hd : d ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr hS.pivot
  have hk : k ≤ Fintype.card n := hS.size.trans (min_le_left _ _)
  have hspan : G j = Submodule.span L⸨X⸩ (Set.range fun t a => spec φ A a t) := by
    rw [hG, Matrix.range_mulVecLin]
    rfl
  have hcol (t : Fin (Fintype.card n)) (ht : t.val < k) :
      B.col t = d • vecMap ι (pivotVec A φ ν I J ⟨t.val, ht⟩) := by
    funext a
    simp only [B, Matrix.col_apply, spec, Matrix.map_apply, centralMatrix, Matrix.of_apply,
      dite_eq_left ht, PowerSeries.map_C, Pi.smul_apply, smul_eq_mul, vecMap_apply, pivotVec]
    change (algebraMap L⟦X⟧ L⸨X⸩) (algebraMap L L⟦X⟧ _) = _
    rw [← IsScalarTower.algebraMap_apply L L⟦X⟧ L⸨X⸩]
    change ι _ = ι _ * ι _
    rw [← map_mul, mul_comm, div_mul_cancel₀ _ hS.pivot]
  have hzero (t : Fin (Fintype.card n)) (ht : ¬ t.val < k) : B.col t = 0 := by
    funext a
    simp [B, Matrix.col, spec, centralMatrix, ht]
  change vecSpan ι (G.sp j) = LinearMap.range B.mulVecLin
  rw [sp_eq_span_pivotVec A φ G j hspan hS, vecSpan_span_range, Matrix.range_mulVecLin]
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro t
    let s : Fin (Fintype.card n) := ⟨t.val, t.isLt.trans_le hk⟩
    have hm : B.col s ∈ Submodule.span L⸨X⸩ (Set.range B.col) :=
      Submodule.subset_span (Set.mem_range_self s)
    have hv := Submodule.smul_mem _ d⁻¹ hm
    rwa [hcol s t.isLt, inv_smul_smul₀ hd] at hv
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro t
    by_cases ht : t.val < k
    · rw [hcol t ht]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
    · rw [hzero t ht]
      exact Submodule.zero_mem _

variable {R n : Type} [CommRing R] [Fintype n]

/-- A common zero pattern on the listed coefficients preserves every pivot test. -/
theorem Tests.of_coeffSet {r : Type} [Fintype r] {A : Matrix n r R⟦X⟧}
    {L K : Type} [Field L] [Field K] {φ : R →+* L} {ψ : R →+* K}
    {N k ν : ℕ} {I : Fin k → n} {J : Fin k → r}
    (h : Tests N A φ k ν I J) (e : ∀ u ∈ coeffSet A N, ψ u = 0 ↔ φ u = 0) :
    Tests N A ψ k ν I J := by
  have hk := h.size.trans (min_le_left _ _)
  have he {l : ℕ} (U : Fin l → n) (V : Fin l → r) (hl : l ≤ Fintype.card n + 1)
      {t : ℕ} (ht : t ≤ N) := e _ (coeff_mem_coeffSet A U V hl ht)
  exact ⟨h.size, h.order,
    fun U V t ht => (he U V (Nat.succ_le_succ hk) ht).mpr (h.rank U V t ht),
    fun U V t ht => (he U V (by omega) (ht.le.trans h.order)).mpr (h.low U V t ht),
    mt (he I J (by omega) h.order).mp h.pivot⟩

variable [IsNoetherianRing R]

/-- One step retains a finite column description after specialization,
including points at which the rank or the least minor order changes. -/
theorem HasColumns.constant_sp {F : FlagFamily R n} {j : ℤ} (h : HasColumns F j) :
    HasColumns (fun L _ φ => (F L φ).sp.vecScale (algebraMap L L⸨X⸩)) j := by
  classical
  obtain ⟨r, ι, fr, fi, A, S, hS, cols⟩ := h
  choose N hN using fun a => exists_stratum (A a)
  refine ⟨Fin (Fintype.card n), Σ a : ι, Strata n r (N a), inferInstance, inferInstance,
    fun ⟨a, _, ν, I, J⟩ => centralMatrix (A a) ν I J,
    S ∪ ⋃ a, coeffSet (A a) (N a),
    hS.union (Set.finite_iUnion fun a => coeffSet_finite _ _), ?_⟩
  intro L _ φ
  obtain ⟨a, ha⟩ := cols φ
  obtain ⟨k, ν, I, J, hφ⟩ := (hN a φ).1
  have ht := ((hN a φ).2 k ν I J).mp hφ
  have hk := ht.size.trans (min_le_left _ _)
  refine ⟨⟨a, ⟨k, Nat.lt_succ_of_le hk⟩, ⟨ν, Nat.lt_succ_of_le ht.order⟩, I, J⟩, ?_⟩
  intro K _ ψ he
  have hψ := ((hN a ψ).2 k ν I J).mpr (ht.of_coeffSet fun u hu =>
    he u (.inr (Set.mem_iUnion.mpr ⟨a, hu⟩)))
  exact sp_eq_range_central (A a) ψ (F K ψ) j (ha ψ fun u hu => he u (.inl hu)) hψ

end SectionConjecture.LogBound.SeedCategory.Pivot
