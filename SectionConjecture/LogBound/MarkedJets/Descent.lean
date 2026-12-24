import SectionConjecture.LogBound.Specialization.Selected

/-!
# Descending the original marked coordinates

Lemma 12.2 (`lem:equations`). Field descent is needed on the
original tuple first. This avoids having to assume algebraicity
of the other coordinates in the completed chart.
-/

namespace SectionConjecture.LogBound.MarkedJets

noncomputable section

open SectionConjecture.LogBound.Specialization IntermediateField
variable {k L M ι : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
  [Field M] [Algebra k M] {x : ι → L}

/-- One algebraic coordinate in the ambient field already
belongs to the image of the algebraically closed ground field. -/
theorem belongs {z : M} (h : IsAlgebraic k z) : z ∈ (Algebra.ofId k M).range := by
  have hz := (mem_algebraicClosure_iff (F := k)).mpr h
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k M)] at hz
  exact hz

/-- Recover a single point over the ground field from an
ambient evaluation with algebraic original coordinates. -/
theorem descend (f : Algebra.adjoin k (Set.range x) →ₐ[k] M)
    (h : ∀ i, IsAlgebraic k (f (input k x i))) :
    ∃ g : Algebra.adjoin k (Set.range x) →ₐ[k] k, (Algebra.ofId k M).comp g = f := by
  let e := Algebra.ofId k M
  have ha : Algebra.adjoin k (Set.range (input k x)) ≤ e.range.comap f := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact belongs (h i)
  have hv (z : Algebra.adjoin k (Set.range x)) : f z ∈ e.range :=
    ha (Specialization.lift (a := x) le_rfl (r := z) z.property)
  let j := AlgEquiv.ofInjective e e.injective
  let g := f.codRestrict e.range hv
  refine ⟨j.symm.toAlgHom.comp g, ?_⟩
  exact AlgHom.ext fun z => congrArg Subtype.val (j.apply_symm_apply (g z))

open OAI.NumberTheory.Transcendence.Arith

/-- Apply descent to the closed tuple, preserving the height
measured over its own number field. The ambient field need
not be algebraic. -/
theorem from_sample [CharZero k] [CharZero M] {F : Type} [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] (f : Algebra.adjoin k (Set.range x) →ₐ[k] M)
    (e : F →+* M) (w : ι → F) (hw : ∀ i, e (w i) = f (input k x i)) :
    ∃ g : Algebra.adjoin k (Set.range x) →ₐ[k] k, (Algebra.ofId k M).comp g = f ∧
      affineHeight (g ∘ input k x) = affineHeight w := by
  have hi (i : ι) : IsAlgebraic k (f (input k x i)) := by
    rw [← hw]
    exact ((Algebra.IsIntegral.isIntegral (R := ℚ) (w i)).map e.toRatAlgHom).isAlgebraic.tower_top k
  obtain ⟨g, hg⟩ := descend f hi
  refine ⟨g, hg, ?_⟩
  rw [← affineHeight_map (Algebra.ofId k M) (g ∘ input k x), ← affineHeight_map e w]
  exact congrArg affineHeight (funext fun i => (DFunLike.congr_fun hg _).trans (hw i).symm)

end
end SectionConjecture.LogBound.MarkedJets
