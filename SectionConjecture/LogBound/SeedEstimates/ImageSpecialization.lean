import SectionConjecture.LogBound.SeedEstimates.OutputColumn
import SectionConjecture.LogBound.SeedEstimates.SpChange

/-!
# The specialized Laurent image in the supplied marking

At an image node of M3, first take the full image over the Laurent field.
The normalized columns are adapted to it and form an integral basis.
Specializing this basis gives exactly the analytic frame at zero for
every marking in the common window, including both centres.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation SeedCategory PowerSeries
open scoped PowerSeries LaurentSeries

variable {K : Type} [Field K] {m n : ℕ}

/-- The image of a coordinate step is spanned by its columns of the specified degrees. -/
private theorem step_span (M : Matrix (Fin n) (Fin m) K) (d : Fin m → ℤ) (p : ℤ) :
    push M (std d) p = Submodule.span K (Set.range
      (M.submatrix id (Subtype.val : StepIx d p → Fin m)).col) := by
  have hone : Shows (std (R := K) d) d 1 := Shows.one
  rw [push, hone.span p, Submodule.map_span, ← Set.range_comp]
  have he : M.mulVecLin ∘ (fun i : StepIx d p =>
      (1 : Matrix (Fin m) (Fin m) K).col i.val) =
      (M.submatrix id (Subtype.val : StepIx d p → Fin m)).col := by
    funext i
    rw [Function.comp_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_single_one,
      Matrix.one_mulVec, Matrix.mulVec_single_one]
    rfl
  rw [he]

/-- For M3 of the Addendum, Proposition `prop:moving`. The invertible output frame is
adapted to the whole image once its columns have the prescribed degrees and the
corresponding bounds hold for the ranks of the incoming steps. -/
theorem framed_of_rank (M : Matrix (Fin n) (Fin m) K) (A : Matrix (Fin n) (Fin n) K)
    (d : Fin m → ℤ) (e : Fin n → ℤ) (hA : IsUnit A)
    (hcol : ∀ j, A.col j ∈ push M (std d) (e j))
    (hr : ∀ p : ℤ, (M.submatrix id (Subtype.val : StepIx d p → Fin m)).rank ≤
      Fintype.card (StepIx e p)) : push M (std d) = framed A e := by
  have hm : Antitone (push M (std d)) := fun _ _ h => Submodule.map_mono (anti_std h)
  have hle : push A (std e) ≤ push M (std d) := push_le.mpr ((maps_std_left hm).mpr hcol)
  change push M (std d) = push A (std e)
  funext p
  symm
  refine Submodule.eq_of_le_of_finrank_le (hle p) ?_
  rw [step_span M d p, ← Matrix.rank_eq_finrank_span_cols, step_span A e p]
  have hi : LinearIndependent K (A.submatrix id (Subtype.val : StepIx e p → Fin n)).col :=
    (Matrix.linearIndependent_cols_iff_isUnit.mpr hA).comp
      (Subtype.val : StepIx e p → Fin n) Subtype.val_injective
  rw [finrank_span_eq_card hi]
  exact hr p

variable {R : Type} [CommRing R]
    (q : GradedChoice m n) (d : Fin m → ℤ)
    (f : Matrix (Fin n) (Fin m) R) (P : Matrix (Fin m) (Fin m) R⟦X⟧)

local notation "B₀" => f.map PowerSeries.C * P

/-- The full outgoing Laurent flag at an arbitrary specialization, keeping
the selected columns, orders and tests from the original open. -/
theorem image_framed (φ : R →+* K) (h : q.Tests d (B₀)) :
    ModuleFlag.map (castL (f.map φ)) (framed (Pivot.spec φ P) d) =
      framed (Pivot.spec φ (q.output (B₀))) q.e := by
  change push _ (push _ (std d)) = _
  rw [← push_mul, ← Pivot.spec_mul]
  have hu := q.output_unit d (B₀) h φ
  let ψ := algebraMap K⟦X⟧ K⸨X⸩
  exact framed_of_rank _ _ d q.e (hu.map (RingHom.mapMatrix ψ))
    (q.output_col d (B₀) h φ) (q.image_rank d (B₀) h φ)

/-- The flag at zero is obtained by specializing the saturated Laurent
image. The matrix being reduced is a basis of the lattice over K⟦X⟧. -/
theorem image_sp (φ : R →+* K) (h : q.Tests d (B₀)) :
    (ModuleFlag.map (castL (f.map φ)) (framed (Pivot.spec φ P) d)).sp =
      framed (((q.output (B₀)).map constantCoeff).map φ) q.e := by
  rw [image_framed q d f P φ h]
  let U := (q.output_unit d (B₀) h φ).unit
  refine (ModuleFlag.sp_framed U q.e).trans ?_
  apply congrArg (fun M => framed M q.e)
  ext i j
  change constantCoeff (PowerSeries.map φ (q.output (B₀) i j)) =
    φ (constantCoeff (q.output (B₀) i j))
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

/-- Both retained centres may use the same ordinary family and its series. -/
theorem image_zero {α : Type} {W : Set α} (φ : α → R →+* ℂ)
    (Ψ : α → ℂ → Matrix (Fin n) (Fin n) ℂ)
    (h : q.Tests d (B₀)) (hs : HasSeriesFrame W φ (q.output (B₀)) Ψ)
    (y : α) (hy : y ∈ W) :
    (ModuleFlag.map (castL (f.map (φ y))) (framed (Pivot.spec (φ y) P) d)).sp =
      push (Ψ y 0) (std q.e) := by
  rw [image_sp q d f P (φ y) h]
  have heq : ((q.output (B₀)).map constantCoeff).map (φ y) = Ψ y 0 := by
    ext i j
    have ht := congrArg constantCoeff (hs y hy i j)
    rw [constantCoeff_taylorSeries, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply] at ht
    exact ht.symm
  rw [heq]
  rfl

/-- Read the specialized image in the supplied marked basis. -/
theorem image_marked {α I : Type} {W : Set α} (φ : α → R →+* ℂ)
    (Ψ : α → ℂ → Matrix (Fin n) (Fin n) ℂ)
    (h : q.Tests d (B₀)) (hs : HasSeriesFrame W φ (q.output (B₀)) Ψ)
    (T : Matrix I (Fin n) ℂ) (hT : Function.Bijective T.mulVecLin) (y : α) (hy : y ∈ W) :
    (ModuleFlag.map (castL T) (ModuleFlag.map (castL (f.map (φ y)))
      (framed (Pivot.spec (φ y) P) d))).sp =
      push T (push (Ψ y 0) (std q.e)) := by
  rw [sp_change T hT, image_zero q d f P φ Ψ h hs y hy]

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
