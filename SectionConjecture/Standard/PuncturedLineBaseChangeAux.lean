import SectionConjecture.Curves.LineInertia
import SectionConjecture.Standard.RatFuncConstantExtension

/-!
# Inertia under restriction to a subfield of the algebraic closure

Let `ι : L₀ → L` be a field embedding and let `σ₀ ∈ Gal(L₀/F₀)`, `σ ∈ Gal(L/F)` satisfy
`ι ∘ σ₀ = σ ∘ ι`. If `σ` lies in the inertia group of a valuation subring `W` of `L`, then `σ₀`
lies in the inertia group of `W ∩ L₀`. Used for `exists_baseChange_punctured_line`.
-/

namespace SectionConjecture.Standard

open ValuationSubring
open scoped Pointwise

variable {F₀ F L₀ L : Type*} [Field F₀] [Field F] [Field L₀] [Field L] [Algebra F₀ L₀]
  [Algebra F L]

/-- A valuation subring stable under `σ` has a restriction stable under `σ₀`. -/
theorem comap_smul_eq_of_comm (ι : L₀ →+* L) (σ₀ : Gal(L₀/F₀)) (σ : Gal(L/F))
    (hσ : ∀ x, ι (σ₀ x) = σ (ι x)) (W : ValuationSubring L) (hW : σ • W = W) :
    σ₀ • W.comap ι = W.comap ι := by
  ext x
  have h : ι (σ₀⁻¹ x) = σ⁻¹ (ι x) := by
    have h1 : σ₀ (σ₀⁻¹ x) = x := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    have h2 := hσ (σ₀⁻¹ x)
    rw [h1] at h2
    rw [h2, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  rw [mem_pointwise_smul_iff_inv_smul_mem, mem_comap, mem_comap, AlgEquiv.smul_def, h,
    ← AlgEquiv.smul_def, ← mem_pointwise_smul_iff_inv_smul_mem, hW]

/-- An element of the decomposition group of `W` restricts to the decomposition group of
`W ∩ L₀`. -/
theorem mem_decompositionSubgroup_comap (ι : L₀ →+* L) (σ₀ : Gal(L₀/F₀)) (σ : Gal(L/F))
    (hσ : ∀ x, ι (σ₀ x) = σ (ι x)) (W : ValuationSubring L) (hW : σ ∈ decompositionSubgroup F W) :
    σ₀ ∈ decompositionSubgroup F₀ (W.comap ι) :=
  MulAction.mem_stabilizer_iff.mpr
    (comap_smul_eq_of_comm ι σ₀ σ hσ W (MulAction.mem_stabilizer_iff.mp hW))

/-- Nonunits of `W ∩ L₀` are the elements whose image is a nonunit of `W`. -/
theorem mem_comap_nonunits_iff (ι : L₀ →+* L) (W : ValuationSubring L) (y : L₀) :
    y ∈ (W.comap ι).nonunits ↔ ι y ∈ W.nonunits := by
  rw [mem_nonunits_iff_or, mem_nonunits_iff_or, mem_comap, map_inv₀,
    map_eq_zero_iff ι ι.injective]

/-- If `σ` moves every element of `W` by a nonunit, then `σ₀` moves every element of `W ∩ L₀`
by a nonunit. -/
theorem sub_mem_nonunits_comap (ι : L₀ →+* L) (σ₀ : Gal(L₀/F₀)) (σ : Gal(L/F))
    (hσ : ∀ x, ι (σ₀ x) = σ (ι x)) (W : ValuationSubring L)
    (h : ∀ x ∈ W, σ x - x ∈ W.nonunits) :
    ∀ x ∈ W.comap ι, σ₀ x - x ∈ (W.comap ι).nonunits := by
  intro x hx
  rw [mem_comap_nonunits_iff, map_sub, hσ]
  exact h _ hx

/-- A valuation subring of an integral extension containing the base field is everything. -/
theorem mem_of_algebraMap_mem [Algebra.IsIntegral F₀ L₀] (V : ValuationSubring L₀)
    (h : ∀ a : F₀, algebraMap F₀ L₀ a ∈ V) (x : L₀) : x ∈ V := by
  let : Algebra F₀ V := ((algebraMap F₀ L₀).codRestrict V h).toAlgebra
  have : IsScalarTower F₀ V L₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((Algebra.IsIntegral.isIntegral (R := F₀) x).tower_top (A := V))
  exact hy ▸ y.2

end SectionConjecture.Standard
