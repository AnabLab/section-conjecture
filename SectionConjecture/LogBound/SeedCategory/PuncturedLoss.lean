import SectionConjecture.LogBound.SeedEstimates.Puncture
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Specialization
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.IntegralFrames
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# Loss on a punctured analytic ray

Step 6 of ordinary generation for #2721, trperiod 1129–1155.
Only the Betti frame has to be analytic. The filtration on the right of the loss inclusion is
enlarged by the residue image, which may change the rank at the origin.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pinned

open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree (laurentMatrix)
open Filter Topology
open scoped LaurentSeries

open Matrix
open scoped PowerSeries

section Columns

variable {n J K : Type} [Fintype n] [Fintype J] [Field K]

/-- Columns of degree at least `p`, together with all residue columns. -/
private def enlarged (M N : Matrix n n K) (d : n → ℤ) (p : ℤ) :
    Matrix n ({j // p ≤ d j} ⊕ n) K :=
  Matrix.of fun i => Sum.elim (fun j => M i j.val) (N i)

private theorem span_enlarged (M N : Matrix n n K) (d : n → ℤ) (p : ℤ) :
    Submodule.span K (Set.range (enlarged M N d p).col) =
      framed M d p ⊔ N.mulVecLin.range := by
  classical
  rw [Matrix.range_mulVecLin]
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le ?_ (Submodule.span_le.mpr ?_))
  · rintro _ ⟨j | j, rfl⟩
    · apply Submodule.mem_sup_left
      change M.col j.val ∈ framed M d p
      rw [← mulVec_single_one]
      exact Submodule.mem_map_of_mem (FlagInterpolation.single_std.mpr j.property)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_framed.mp hy
    rw [Matrix.mulVec_eq_sum]
    apply Submodule.sum_mem
    intro j _
    rw [op_smul_eq_smul]
    rcases lt_or_ge (d j) p with hj | hj
    · rw [hx j hj, zero_smul]
      exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl ⟨j, hj⟩, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨Sum.inr j, rfl⟩

private def adjoinColumn (B : Matrix n J K) (v : n → K) : Matrix n (Option J) K :=
  Matrix.of fun i j => j.elim (v i) (B i)

private theorem rank_adjoin (B : Matrix n J K) (v : n → K) :
    B.rank = (adjoinColumn B v).rank ↔ v ∈ Submodule.span K (Set.range B.col) := by
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
  have le : Submodule.span K (Set.range B.col) ≤
      Submodule.span K (Set.range (adjoinColumn B v).col) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨some j, rfl⟩
  constructor
  · intro h
    rw [Submodule.eq_of_le_of_finrank_eq le h]
    exact Submodule.subset_span ⟨none, rfl⟩
  · intro hv
    suffices h : Submodule.span K (Set.range B.col) =
        Submodule.span K (Set.range (adjoinColumn B v).col) by rw [h]
    refine le_antisymm le (Submodule.span_le.mpr ?_)
    rintro _ ⟨_ | j, rfl⟩
    · exact hv
    · exact Submodule.subset_span ⟨j, rfl⟩

/-- Each column is tested at its own degree. No invertibility of the
frame at the origin or anywhere on the ray is needed. -/
private theorem loss_iff_ranks (N M : Matrix n n K) (d : n → ℤ) (m : ℤ) (H : Matrix n n K) :
    LossMod N (framed M d) m H ↔ ∀ i,
      (enlarged M N d (d i - m)).rank =
        (adjoinColumn (enlarged M N d (d i - m)) ((H * M).col i)).rank := by
  let G := fun p => framed M d (p - m) ⊔ N.mulVecLin.range
  have anti : Antitone G := by
    intro p q hp
    exact sup_le_sup (Submodule.map_mono
      (FlagInterpolation.anti_std (show p - m ≤ q - m by omega))) le_rfl
  simp_rw [rank_adjoin, span_enlarged]
  rw [LossMod.iff]
  change FlagInterpolation.push H (FlagInterpolation.push M (FlagInterpolation.std d)) ≤ G ↔ _
  rw [← FlagInterpolation.push_mul, FlagInterpolation.push_le,
    FlagInterpolation.maps_std_left anti]

end Columns

section Laurent

variable {n J : Type}

private theorem constant_laurent (c : ℂ) :
    algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (taylorSeries 0 (fun _ => c)) = algebraMap ℂ ℂ⸨X⸩ c := by
  rw [taylorSeries_const, IsScalarTower.algebraMap_apply ℂ ℂ⟦X⟧ ℂ⸨X⸩ c]
  rfl

private theorem laurent_enlarged (A : ℂ → Matrix n n ℂ) (N : Matrix n n ℂ)
    (d : n → ℤ) (p : ℤ) :
    laurentMatrix (fun z => enlarged (A z) N d p) =
      enlarged (laurentMatrix A) (castL N) d p := by
  refine Matrix.ext fun i j => ?_
  cases j with
  | inl => rfl
  | inr j => exact constant_laurent (N i j)

private theorem laurent_adjoin (B : ℂ → Matrix n J ℂ) (C : ℂ → Matrix n n ℂ) (i : n) :
    laurentMatrix (fun z => adjoinColumn (B z) ((C z).col i)) =
      adjoinColumn (laurentMatrix B) ((laurentMatrix C).col i) := by
  refine Matrix.ext fun j k => ?_
  cases k <;> rfl

private theorem laurent_left [Fintype n] (H : Matrix n n ℂ) (A : ℂ → Matrix n n ℂ)
    (ha : ∀ i j, AnalyticAt ℂ (fun z => A z i j) 0) :
    laurentMatrix (fun z => H * A z) = castL H * laurentMatrix A := by
  refine Matrix.ext fun i j => ?_
  simp only [laurentMatrix, Matrix.of_apply, Matrix.mul_apply]
  rw [taylorSeries_fun_sum (f := fun k z => H i k * A z k j)
    (fun k _ => analyticAt_const.mul (ha k j)), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [taylorSeries_const_mul, map_mul, ← taylorSeries_const 0 (H i k), constant_laurent]
  rfl

end Laurent

/-- The first argument is the rank comparison in LaurentRank.
The neighbourhood works simultaneously for all filtration steps. -/
theorem loss_punctured
    (ranks : ∀ {I J : Type} [Fintype I] [Fintype J] (A : ℂ → Matrix I J ℂ),
      (∀ i l, AnalyticAt ℂ (fun z => A z i l) 0) →
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), (A z).rank = (laurentMatrix A).rank)
    {n : Type} [Fintype n] (A : ℂ → Matrix n n ℂ) (d : n → ℤ)
    (ha : ∀ i l, AnalyticAt ℂ (fun z => A z i l) 0)
    (N H : Matrix n n ℂ) (m : ℤ)
    (loss : LossMod (castL N) (framed (laurentMatrix A) d) m (castL H)) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), LossMod N (framed (A z) d) m H := by
  rw [loss_iff_ranks] at loss
  simp_rw [loss_iff_ranks]
  apply eventually_all.mpr
  intro i
  let B := fun z => enlarged (A z) N d (d i - m)
  let C := fun z => H * A z
  have hB : ∀ j l, AnalyticAt ℂ (fun z => B z j l) 0 := by
    rintro j (l | l)
    · exact ha j l.val
    · exact analyticAt_const
  have hC : ∀ j l, AnalyticAt ℂ
      (fun z => adjoinColumn (B z) ((C z).col i) j l) 0 := by
    rintro j (_ | l)
    · change AnalyticAt ℂ (fun z => (H * A z) j i) 0
      simp only [Matrix.mul_apply]
      exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (ha k i)
    · exact hB j l
  filter_upwards [ranks B hB, ranks (fun z => adjoinColumn (B z) ((C z).col i)) hC]
    with z hb hc
  change (B z).rank = (adjoinColumn (B z) ((C z).col i)).rank
  rw [hb, hc, laurent_adjoin]
  unfold B C
  rw [laurent_enlarged, laurent_left H A ha]
  exact loss i

end SectionConjecture.LogBound.SeedCategory.Pinned
