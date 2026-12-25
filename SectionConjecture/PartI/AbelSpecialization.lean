import SectionConjecture.Foundations.PlacePoints
import SectionConjecture.PartI.TensorCentre

/-!
# Specialization of a constant trace

An equality of points over a function field extends to the valuation ring by
separatedness. For the trace of an Abel value this gives an equality of sums at
the centres of the places over a point of the projective line.
-/

namespace SectionConjecture.AbelKummer

open AlgebraicGeometry CategoryTheory SAV ConstantExtension
open scoped CategoryTheory.MonObj TensorProduct

variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]

/-- A point over a function field has a prescribed specialization at a place if
it lifts over the valuation ring with the specified reduction. -/
def SpecializesAt (A : AbVar k) (p : A.Point L) (Q : TauCeti.Place k L) (y : A.Point k) :
    Prop :=
  ∃ x : A.Point Q.integers, A.map (IsScalarTower.toAlgHom k Q.integers L) x = p ∧
    ∀ r : Q.integers →ₐ[k] k, A.map r x = y

/-- A sum of conjugates which is constant specializes to the same constant. -/
theorem sum_eq_of_specializesAt [IsAlgClosed k] (hM : TauCeti.IsFunctionField k M)
    (A : AbVar k) (p : A.Point L) (y : A.Point k) {I : Type} [Fintype I]
    (σ : I → L →ₐ[k] M) (V : TauCeti.Place k M) (Q : I → TauCeti.Place k L)
    (α : TauCeti.Place k L → A.Point k)
    (hα : ∀ R, SpecializesAt A p R (α R))
    (hf : ∀ i, ∃ f : (Q i).integers →ₐ[k] V.integers,
      (IsScalarTower.toAlgHom k V.integers M).comp f =
        (σ i).comp (IsScalarTower.toAlgHom k (Q i).integers L))
    (hs : A.map (Algebra.ofId k M) y = ∑ i, A.map (σ i) p) :
    ∑ i, α (Q i) = y := by
  choose x hx hr using hα
  choose f h using hf
  let j := IsScalarTower.toAlgHom k V.integers M
  have hinj : Function.Injective (A.map j) := by
    intro a b hab
    apply Additive.toMul.injective
    exact eq_of_specMap_comp_eq j Subtype.val_injective (congrArg Additive.toMul hab)
  have he : ∑ i, A.map (f i) (x (Q i)) = A.map (Algebra.ofId k V.integers) y := by
    apply hinj
    rw [map_sum, ← A.map_comp, show j.comp (Algebra.ofId k V.integers) =
      Algebra.ofId k M from Subsingleton.elim _ _, hs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← A.map_comp, h i, A.map_comp, hx]
  obtain ⟨r, -⟩ := exists_isLocalHom_residue hM V
  have he' := congrArg (A.map r) he
  rw [map_sum, ← A.map_comp, show r.comp (Algebra.ofId k V.integers) =
    AlgHom.id k k from Subsingleton.elim _ _, A.map_id] at he'
  refine Eq.trans (Finset.sum_congr rfl ?_) he'
  intro i _
  rw [← A.map_comp, hr]

/-- The generic value of a morphism to an abelian variety specializes to its
value at the centre of each place of the scalar-extended function field. -/
theorem specializesAt_tensorCentre {K E : Type} [Field K] [Field E] [Algebra K k]
    [Algebra K E] [IsAlgClosed k] [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L]
    [IsFractionRing (k ⊗[K] E) L] {X : SmoothProjCurve K}
    (ξ : spec K E ⟶ X.toOver) (hL : TauCeti.IsFunctionField k L) (A : AbVar k)
    (a : X.baseChange k ⟶ A.sch) (Q : TauCeti.Place k L) :
    SpecializesAt A (Additive.ofMul (tensorGenericPoint ξ ≫ a)) Q
      (Additive.ofMul (CartesianMonoidalCategory.toUnit (spec k k) ≫
        X.rationalPointOfSpec (tensorCentre ξ hL Q) ≫ a)) := by
  have : IsProper (X.baseChange k).hom := (X.baseChangeModel k).proper
  obtain ⟨l, hl⟩ := exists_valuativeLift Q.integers (tensorGenericPoint (k := k) (L := L) ξ)
  refine ⟨Additive.ofMul (l ≫ a), ?_, fun r ↦ ?_⟩
  · exact congrArg Additive.ofMul ((Category.assoc _ l a).symm.trans (congrArg (· ≫ a) hl))
  have hr : IsLocalHom r.toRingHom :=
    IsLocalHom.of_surjective _ (fun z ↦ ⟨algebraMap k Q.integers z, r.commutes z⟩)
  have he : specMap r ≫ l = CartesianMonoidalCategory.toUnit (spec k k) ≫
      X.rationalPointOfSpec (tensorCentre ξ hL Q) := by
    apply Over.OverMorphism.ext
    apply Limits.pullback.hom_ext
    · have hunit : (CartesianMonoidalCategory.toUnit (spec k k)).left = 𝟙 _ := by
        simp [SAV.spec]
      rw [Over.comp_left, Over.comp_left, hunit, Category.id_comp,
        SmoothProjCurve.rationalPointOfSpec_left, baseChangePoint, Limits.pullback.lift_fst,
        Category.assoc]
      exact (tensorCentre_left_eq ξ hL Q l hl r hr).symm
    · exact (Over.w _).trans (Over.w _).symm
  exact congrArg Additive.ofMul ((Category.assoc _ l a).symm.trans
    ((congrArg (· ≫ a) he).trans (Category.assoc _ _ a)))

end SectionConjecture.AbelKummer
