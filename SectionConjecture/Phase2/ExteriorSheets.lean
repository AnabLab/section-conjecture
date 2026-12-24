import SectionConjecture.Phase2.ExteriorPoint

/-!
# Sheets above the exterior point

Section 3 of *The p-adic section conjecture* supplies an exterior
evaluation over each embedding of the upper field. The stabilizer of
that embedding fixes the evaluated field. Choosing one representative
per orbit gives a map of sheets commuting with the decomposition group.
-/

namespace SectionConjecture.Phase2

open _root_.ValuationSubring UniformSpace

/-- For the sheet map in §3 (`lem:point-transfer`), transport a fixed target
sheet along each orbit. The stabilizer condition makes the transport independent
of the element carrying the representative to a given sheet. -/
private theorem exists_equivariant_of_stabilizers {G X Y : Type*} [Group G]
    [MulAction G X] [MulAction G Y] (y : Y)
    (h : ∀ (g : G) (x : X), g • x = x → g • y = y) :
    ∃ φ : X → Y, ∀ (g : G) (x : X), φ (g • x) = g • φ x := by
  let q : X → MulAction.orbitRel.Quotient G X := Quotient.mk''
  let r (x : X) := (q x).out
  have hrep (x : X) : ∃ b : G, b • r x = x :=
    Quotient.exact (Quotient.out_eq' (q x)).symm
  choose b hb using hrep
  refine ⟨fun x ↦ b x • y, fun g x ↦ ?_⟩
  have hr : r (g • x) = r x :=
    congrArg Quotient.out MulAction.orbitRel.Quotient.quotient_smul_eq
  have hfix : ((b (g • x))⁻¹ * (g * b x)) • r x = r x := by
    rw [mul_smul, inv_smul_eq_iff, mul_smul, hb, ← hr, hb]
  have hy := h _ _ hfix
  rw [mul_smul, inv_smul_eq_iff, mul_smul] at hy
  exact hy.symm

variable {K M : Type} [Field K] [Field M] [Algebra K M]

open scoped Pointwise in
/-- In the point-transfer argument of §3, a decomposition group element
fixes every element approximable by its fixed points. Preservation of the
valuation ring suffices to transport strict comparisons. -/
private theorem fixed_of_approximation {W : ValuationSubring M} {σ : Gal(M / K)}
    (hσ : σ ∈ decompositionSubgroup K W) {x : M}
    (h : ∀ c : M, c ≠ 0 → ∃ y : M, σ y = y ∧ W.valuation (x - y) < W.valuation c) :
    σ x = x := by
  have hv : W.valuation.IsEquiv (W.valuation.comap σ.toRingHom) := by
    refine Valuation.isEquiv_of_val_le_one fun z ↦ ?_
    rw [Valuation.comap_apply, W.valuation_le_one_iff, W.valuation_le_one_iff]
    change z ∈ W ↔ σ z ∈ W
    have hW : σ • W = W := MulAction.mem_stabilizer_iff.mp hσ
    simpa only [hW, AlgEquiv.smul_def] using
      (smul_mem_pointwise_smul_iff (g := σ) (S := W) (x := z)).symm
  by_contra hne
  let b := σ x - x
  have hb : b ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨c, hc⟩ := W.valuation_surjective (min (W.valuation b) (W.valuation (σ.symm b)))
  have hc0 : c ≠ 0 := by
    rw [← W.valuation.pos_iff, hc, lt_min_iff, W.valuation.pos_iff, W.valuation.pos_iff,
      map_ne_zero]
    exact ⟨hb, hb⟩
  obtain ⟨y, hσy, hy⟩ := h c hc0
  rw [hc, lt_min_iff] at hy
  have hy' : W.valuation (σ (x - y)) < W.valuation (σ (σ.symm b)) :=
    hv.lt_iff_lt.mp hy.2
  rw [map_sub, hσy, AlgEquiv.apply_symm_apply] at hy'
  have hlt := W.valuation.map_sub_lt hy' hy.1
  rw [sub_sub_sub_cancel_right] at hlt
  exact lt_irrefl (W.valuation b) hlt

local instance (B : Subgroup Gal(M / K)) (L : IntermediateField K M) :
    MulAction B (L →ₐ[K] M) where
  smul σ i := σ.val.toAlgHom.comp i
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The sheet map in *The p-adic section conjecture*, §3 (`lem:point-transfer`)
and §4 (`prop:first-stage`). An exterior evaluation at every upper sheet
puts the given copy of the normal field in the closure of that sheet's image.
Its stabilizer therefore fixes the inclusion of `E`, and we can choose an
equivariant map without any compatibility assumption on the evaluations. -/
theorem exists_sheet_map_of_exterior_evaluations (W : ValuationSubring M)
    (E U : IntermediateField K M) [FiniteDimensional K E] [Normal K E] :
    letI := Valued.mk' W.valuation
    letI : Algebra K (Completion M) :=
      ((algebraMap M (Completion M)).comp (algebraMap K M)).toAlgebra
    (∀ i : U →ₐ[K] M, HasAffineEvaluation K E (completionClosure i.fieldRange)) →
    ∃ φ : (U →ₐ[K] M) → (E →ₐ[K] M), ∀ σ ∈ decompositionSubgroup K W, ∀ i : U →ₐ[K] M,
      φ (σ.toAlgHom.comp i) = σ.toAlgHom.comp (φ i) := by
  let := Valued.mk' W.valuation
  let : Algebra K (Completion M) :=
    ((algebraMap M (Completion M)).comp (algebraMap K M)).toAlgebra
  intro heval
  have hfix (σ : decompositionSubgroup K W) (i : U →ₐ[K] M) (hi : σ • i = i) :
      σ • E.val = E.val := by
    obtain ⟨j⟩ := (heval i).exists_embedding
    have happrox := valuation_approx_of_normal_completion_embedding E i.fieldRange
      ((completionClosure i.fieldRange).val.comp j)
      (fun t ↦ (mem_completionClosure_iff i.fieldRange _).mp (j t).property)
    refine AlgHom.ext fun x ↦ fixed_of_approximation σ.property fun c hc ↦ ?_
    obtain ⟨y, ⟨u, rfl⟩, hy⟩ := happrox x x.property c hc
    exact ⟨i u, DFunLike.congr_fun hi u, hy⟩
  obtain ⟨φ, hφ⟩ := exists_equivariant_of_stabilizers E.val hfix
  exact ⟨φ, fun σ hσ i ↦ hφ ⟨σ, hσ⟩ i⟩

end SectionConjecture.Phase2
