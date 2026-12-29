import SectionConjecture.LogBound.SeedEstimates.MinorData

/-! # The graded row minor for an inverse image -/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration (dualF dualF_dualF dualF_map)
open FlagInterpolation

variable {I J P : Type}

/-- Passing from the transpose to the original map reverses both gradings.
The indices, selected minor and order of vanishing remain unchanged. -/
def MinorData.neg (t : MinorData I J) : MinorData I J where
  m := t.m
  n := t.n
  i := t.i
  j := t.j
  d := -t.d
  e := -t.e
  σ := t.σ
  degree l := congrArg Neg.neg (t.degree l)
  b := t.b

variable [Fintype I] [Fintype J]

private theorem of_dual_numbered {m : ℕ} {i : Fin m ≃ I} {d : Fin m → ℤ}
    {M : Matrix (Fin m) (Fin m) ℂ} {F : ModuleFlag ℂ I} (hu : IsUnit M)
    (h : dualF F = push (basisMap ℂ i) (push M (std d))) :
    F = push (basisMap ℂ i) (push (M⁻¹)ᵀ (std (-d))) := by
  rw [← dualF_dualF F, h]
  change dualF (ModuleFlag.map (basisMap ℂ i) (push M (std d))) =
    ModuleFlag.map (basisMap ℂ i) (push (M⁻¹)ᵀ (std (-d)))
  rw [dualF_map, dualF_push_std M ((isUnit_iff_isUnit_det _).mp hu) d]
  ext k v
  rw [ModuleFlag.mem_comap, basisMap_transpose_mulVec, ModuleFlag.mem_map]
  simp only [basisMap_mulVec_equiv]
  constructor
  · exact fun hv => ⟨_, hv, by ext; simp⟩
  · rintro ⟨w, hw, rfl⟩
    simpa [Function.comp_assoc] using hw

/-- The full column minor for the dual surjection is the transpose of the
full row minor for the injection, on the same punctured disc. -/
theorem MinorData.Onto.into {t : MinorData I J} {W : Set P}
    {G : P → ℂ → ModuleFlag ℂ I} {H : P → ℂ → ModuleFlag ℂ J}
    {g : P → Matrix I J ℂ}
    (ht : t.Onto W (fun p z => dualF (G p z)) (fun p z => dualF (H p z)) (fun p => (g p)ᵀ)) :
    t.neg.Into W G H g := by
  obtain ⟨r, C, D, c, Φ, Ψ, hr, hC, hD, hc, hΦ, hΨ, h⟩ := ht
  refine ⟨r, _, _, c, dualFam Φ, dualFam Ψ, hr, lt_max_of_lt_left hC, lt_max_of_lt_left hD,
    hc, dual_bounds hΦ, dual_bounds hΨ, ?_⟩
  intro p hp z hz hzr
  obtain ⟨hg, hh, hdet⟩ := h p hp z hz hzr
  have hu := (hΦ p hp z hzr).2.1
  refine ⟨of_dual_numbered hu hg, of_dual_numbered (hΨ p hp z hzr).2.1 hh, ?_⟩
  have hi : (dualFam Φ p z)⁻¹ = (Φ p z)ᵀ := by
    rw [dualFam, transpose_nonsing_inv, nonsing_inv_nonsing_inv]
    rw [det_transpose]
    exact (isUnit_iff_isUnit_det _).mp hu
  have he : ((dualFam Φ p z)⁻¹ * (g p).submatrix t.i t.j * dualFam Ψ p z).submatrix t.σ id =
      (((Ψ p z)⁻¹ * (g p)ᵀ.submatrix t.j t.i * Φ p z).submatrix id t.σ)ᵀ := by
    rw [hi]
    simp only [dualFam, transpose_submatrix, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [← det_transpose, ← he] at hdet
  exact hdet

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
