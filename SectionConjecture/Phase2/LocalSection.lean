import SectionConjecture.PartI.InertiaLift
import SectionConjecture.PartI.PointSection

/-!
# Lifting a section localized at a valuation

Section 7 of *The p-adic section conjecture*, Corollary `cor:decomposition`.
First lift each element to the decomposition group by conjugacy of prolongations.
When the maximal unramified extension is dense, these lifts are unique and
form a continuous birational section.
-/

namespace SectionConjecture.Phase2

open _root_.ValuationSubring
open scoped Pointwise

/-- A section stabilizing the restricted valuation on the maximal unramified extension
lifts pointwise to the decomposition group on the algebraic closure. This is the
surjectivity argument of Corollary `cor:decomposition` in §7 of *The p-adic section conjecture*. -/
theorem exists_decomposition_lift_of_fixedField_invariant {k F : Type} [Field k]
    [CharZero k] [Field F] [Algebra k F] (s : GaloisSection k F) (W : ValuationSubring (Ω F))
    (h : ∀ (g : GK k F) (σ : Gal(Ω F / F)), (σ : Pi1 k F) = s.toHom g →
      ∀ x ∈ IntermediateField.fixedField (inertiaKernel k F), σ x ∈ W ↔ x ∈ W) :
    ∀ g : GK k F, ∃ σ ∈ decompositionSubgroup F W, (σ : Pi1 k F) = s.toHom g := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let E := IntermediateField.fixedField (inertiaKernel k F)
  have hbase : (algebraMap F (Ω F)).fieldRange ≤ E.toSubfield := by
    rintro _ ⟨x, rfl⟩
    exact E.algebraMap_mem x
  have hclosed : E.fixingSubgroup = inertiaKernel k F :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_topologicalClosure _⟩
  intro g
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (s.toHom g)
  have hagree (x : Ω F) (hx : x ∈ E.toSubfield) : x ∈ W ↔ x ∈ σ⁻¹ • W := by
    rw [mem_inv_pointwise_smul_iff, AlgEquiv.smul_def]
    exact (h g σ hσ x hx).symm
  obtain ⟨τ, hτ, hτW⟩ := exists_smul_eq_of_agree_on_subfield E.toSubfield hbase W _ hagree
  have hτI : τ ∈ inertiaKernel k F := by
    rw [← hclosed]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr hτ
  refine ⟨σ * τ, MulAction.mem_stabilizer_iff.mpr ?_, ?_⟩
  · rw [mul_smul, hτW, smul_inv_smul]
  · change QuotientGroup.mk' (inertiaKernel k F) (σ * τ) = s.toHom g
    rw [map_mul]
    change (σ : Pi1 k F) * (τ : Pi1 k F) = s.toHom g
    rw [(QuotientGroup.eq_one_iff _).mpr hτI, mul_one, hσ]

/-- The injectivity in Corollary `cor:decomposition` of the p-adic section conjecture
preprint, Section 7, given density of the maximal unramified field for the valuation.
A valuation-ring-preserving automorphism of the algebraic closure fixing that field
must fix every element, by the ultrametric inequality. -/
theorem eq_one_of_dense_fixedField {k F : Type} [Field k] [Field F] [Algebra k F]
    (W : ValuationSubring (Ω F))
    (hd : ∀ x b : Ω F, b ≠ 0 → ∃ y ∈ IntermediateField.fixedField (inertiaKernel k F),
      W.valuation (x - y) < W.valuation b)
    (σ : Gal(Ω F / F)) (hσ : σ ∈ decompositionSubgroup F W) (hm : σ ∈ inertiaKernel k F) :
    σ = 1 := by
  have hσW : σ • W = W := MulAction.mem_stabilizer_iff.mp hσ
  have he : W.valuation.IsEquiv (W.valuation.comap σ.toRingHom) :=
    Valuation.isEquiv_of_val_le_one fun x ↦ by
      change W.valuation x ≤ 1 ↔ W.valuation (σ x) ≤ 1
      rw [W.valuation_le_one_iff, W.valuation_le_one_iff]
      have hx := smul_mem_pointwise_smul_iff (g := σ) (S := W) (x := x)
      rw [hσW] at hx
      exact hx.symm
  have hlt {a b : Ω F} (h : W.valuation a < W.valuation b) :
      W.valuation (σ a) < W.valuation (σ b) :=
    (Valuation.isEquiv_iff_val_lt_val.mp he).mp h
  apply AlgEquiv.ext
  intro x
  change σ x = x
  by_contra hne
  have hne' : x ≠ σ.symm x := fun h ↦
    hne ((congrArg σ h).trans (σ.apply_symm_apply x))
  obtain ⟨y, hy, hy₁, hy₂⟩ : ∃ y ∈ IntermediateField.fixedField (inertiaKernel k F),
      W.valuation (x - y) < W.valuation (σ x - x) ∧
      W.valuation (x - y) < W.valuation (x - σ.symm x) := by
    rcases le_total (W.valuation (σ x - x)) (W.valuation (x - σ.symm x)) with h | h
    · obtain ⟨y, hy, hy'⟩ := hd x (σ x - x) (sub_ne_zero.mpr hne)
      exact ⟨y, hy, hy', hy'.trans_le h⟩
    · obtain ⟨y, hy, hy'⟩ := hd x (x - σ.symm x) (sub_ne_zero.mpr hne')
      exact ⟨y, hy, hy'.trans_le h, hy'⟩
  have hfix : σ y = y := (IntermediateField.mem_fixedField_iff (inertiaKernel k F) y).mp hy σ hm
  have hσy : W.valuation (σ x - y) < W.valuation (σ x - x) := by
    simpa only [map_sub, hfix, σ.apply_symm_apply] using hlt hy₂
  have hsmall := W.valuation.map_sub_lt hσy hy₁
  rw [sub_sub_sub_cancel_right] at hsmall
  exact (lt_irrefl _) hsmall

/-- A section taking values in the image of a decomposition group lifts to the
birational Galois group when projection is injective on that decomposition group.
The inverse on its image is continuous by compactness, as in the proof of
`cor:decomposition` and `lem:no-rank-one-section` in the p-adic section conjecture preprint. -/
theorem exists_birational_lift {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]
    (s : GaloisSection k F) (W : ValuationSubring (Ω F))
    (hl : ∀ g : GK k F, ∃ σ ∈ decompositionSubgroup F W, (σ : Pi1 k F) = s.toHom g)
    (hi : ∀ σ ∈ decompositionSubgroup F W, σ ∈ inertiaKernel k F → σ = 1) :
    ∃ t : GK k F →ₜ* Gal(Ω F / F), (∀ g, res k F (t g) = g) ∧
      ∀ g, (t g : Pi1 k F) = s.toHom g := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : T1Space (Pi1 k F) :=
    QuotientGroup.t1Space_iff.mpr (Subgroup.isClosed_topologicalClosure _)
  let D := decompositionSubgroup F W
  let q : D →* Pi1 k F := (QuotientGroup.mk' (inertiaKernel k F)).comp D.subtype
  have hqin : Function.Injective q := (injective_iff_map_eq_one q).mpr fun d hd ↦
    Subtype.ext (hi d.val d.property ((QuotientGroup.eq_one_iff _).mp hd))
  have hlift (g : GK k F) : ∃ d : D, q d = s.toHom g := by
    obtain ⟨σ, hσ, he⟩ := hl g
    exact ⟨⟨σ, hσ⟩, he⟩
  choose u hu using hlift
  let f : GK k F →* D :=
    { toFun := u
      map_one' := hqin (by rw [hu, map_one, map_one])
      map_mul' := fun g g' ↦ hqin (by simp only [hu, map_mul]) }
  have : CompactSpace D :=
    isCompact_iff_compactSpace.mp (isClosed_decompositionSubgroup W).isCompact
  have hqc : Continuous q := QuotientGroup.continuous_mk.comp continuous_subtype_val
  have hcomp : q ∘ f = s.toHom := funext hu
  have hfc : Continuous f := by
    apply (hqc.isClosedEmbedding hqin).isEmbedding.continuous_iff.mpr
    rw [hcomp]
    exact s.toHom.continuous
  let t : GK k F →ₜ* Gal(Ω F / F) :=
    ⟨D.subtype.comp f, continuous_subtype_val.comp hfc⟩
  exact ⟨t, fun g ↦ s.isSection g (t g) (hu g), hu⟩

end SectionConjecture.Phase2
