import SectionConjecture.PartI.AbelSpecialization
import SectionConjecture.PartI.ConstantCharts
import SectionConjecture.Foundations.AbelJacobiSystem
import SectionConjecture.Foundations.AbVarProduct

/-!
# Abel values over the valuation ring of a place

Let `X` be a smooth projective curve over `K` with function field `E`, let `k ⊇ K` be
algebraically closed and let `L` be the fraction field of `k ⊗_K E`. A morphism `φ : X_k → J_k` to
the base change of an abelian variety `J` over `K` has a generic value over `L`. For every place
`R` of `L / k`, this value comes from a point of `J` over the valuation ring `𝒪_R`. Its reductions
along the `k`-algebra maps `𝒪_R → k` are the Abel values at the centre of `R`. Read in a field
`M ⊇ L`, the generic value is the Abel value at the point of `X` underlying `Spec M → Spec L`.

This is the specialization step of Proposition 7.2 (layerfinite.tex l.94–99): the values of a
point of an abelian variety over the chart of a cover at the points of the chart are Abel values.
-/

namespace SectionConjecture.ConstantExtension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SAV
open scoped TensorProduct

noncomputable section

variable {K k : Type} [Field K] [Field k] [Algebra K k]

/-- A point of the base change `J_k` over a `k`-algebra `S`, as a point of `J` over `S`: compose
with the projection `J_k → J`. Over a field `S` this is the inverse of
`baseChangeAbVarPointEquiv`; here `S` may be any `k`-algebra, such as the valuation ring of a
place. -/
def basePoint (J : TauCeti.AlgebraicGeometry.AbelianVariety K) {S : Type} [CommRing S]
    [Algebra k S] [Algebra K S] [IsScalarTower K k S] (x : SAV.spec k S ⟶ (J.baseChange k).toOver) :
    (ofTC J).Point S :=
  Additive.ofMul (Over.homMk (x.left ≫ SmoothProjCurve.baseChangeFst J k) (by
    have h1 : SmoothProjCurve.baseChangeFst J k ≫ J.toOver.hom =
        (J.baseChange k).toOver.hom ≫ (SAV.spec K k).hom := pullback.condition
    have h2 : x.left ≫ (J.baseChange k).toOver.hom = (SAV.spec k S).hom := Over.w x
    change (x.left ≫ SmoothProjCurve.baseChangeFst J k) ≫ J.toOver.hom = _
    rw [Category.assoc, h1, ← Category.assoc, h2]
    simp only [SAV.spec, Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]))

/-- The underlying morphism of `basePoint`. -/
theorem basePoint_left (J : TauCeti.AlgebraicGeometry.AbelianVariety K) {S : Type} [CommRing S]
    [Algebra k S] [Algebra K S] [IsScalarTower K k S] (x : SAV.spec k S ⟶ (J.baseChange k).toOver) :
    (Additive.toMul (basePoint J x)).left = x.left ≫ SmoothProjCurve.baseChangeFst J k :=
  rfl

/-- `basePoint` is natural in the `k`-algebra. -/
theorem map_basePoint (J : TauCeti.AlgebraicGeometry.AbelianVariety K) {S T : Type} [CommRing S]
    [Algebra k S] [Algebra K S] [IsScalarTower K k S] [CommRing T] [Algebra k T] [Algebra K T]
    [IsScalarTower K k T] (f : S →ₐ[k] T) (x : SAV.spec k S ⟶ (J.baseChange k).toOver) :
    (ofTC J).map (f.restrictScalars K) (basePoint J x) = basePoint J (specMap f ≫ x) := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change (specMap (f.restrictScalars K)).left ≫ x.left ≫ SmoothProjCurve.baseChangeFst J k =
    ((specMap f).left ≫ x.left) ≫ SmoothProjCurve.baseChangeFst J k
  exact (Category.assoc _ _ _).symm

/-- On `k`-points, `basePoint` of the value of `φ : X_k → J_k` at a `k`-point is the Abel value
(as in `abelValue_id_eq`). -/
theorem basePoint_eq_abelValue {X : SmoothProjCurve K}
    (J : TauCeti.AlgebraicGeometry.AbelianVariety K) (φ : X.baseChange k ⟶ (J.baseChange k).toOver)
    (w : SAV.spec K k ⟶ X.toOver) :
    basePoint J (CartesianMonoidalCategory.toUnit (SAV.spec k k) ≫ X.rationalPointOfSpec w ≫ φ) =
      abelValue (ofTC J) φ (AlgHom.id K k) w := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  have hu : (CartesianMonoidalCategory.toUnit (SAV.spec k k)).left = 𝟙 _ := by
    simp [SAV.spec]
  change ((CartesianMonoidalCategory.toUnit (SAV.spec k k)).left ≫
      (X.rationalPointOfSpec w).left ≫ φ.left) ≫ SmoothProjCurve.baseChangeFst J k =
    baseChangePoint (AlgHom.id K k) w ≫ φ.left ≫
      Limits.pullback.fst J.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K k)))
  rw [hu, SmoothProjCurve.rationalPointOfSpec_left, Category.id_comp]
  exact Category.assoc _ _ _

/-- Points of an abelian variety with values in a domain are determined by their images under an
injective map (`eq_of_specMap_comp_eq`). -/
theorem map_injective_of_injective (A : SAV.AbVar K) {S T : Type} [CommRing S] [IsDomain S]
    [CommRing T] [Algebra K S] [Algebra K T] (i : S →ₐ[K] T) (hi : Function.Injective i) :
    Function.Injective (A.map i) := fun _ _ h ↦
  Additive.toMul.injective (eq_of_specMap_comp_eq i hi (congrArg Additive.toMul h))

/-- `basePoint` of the value of `φ : X_k → J_k` at a point `w` of `X_k` over a field `M ⊇ k` is the
Abel value at the underlying point `v` of `X`. -/
theorem basePoint_comp_eq_abelValue {X : SmoothProjCurve K}
    (J : TauCeti.AlgebraicGeometry.AbelianVariety K) (φ : X.baseChange k ⟶ (J.baseChange k).toOver)
    {M : Type} [Field M] [Algebra k M] [Algebra K M] [IsScalarTower K k M]
    (w : SAV.spec k M ⟶ X.baseChange k) (v : SAV.spec K M ⟶ X.toOver)
    (hv : w.left ≫ pullback.fst X.toOver.hom (SAV.spec K k).hom = v.left) :
    basePoint J (w ≫ φ) = abelValue (ofTC J) φ (IsScalarTower.toAlgHom K k M) v := by
  have hw : baseChangePoint (IsScalarTower.toAlgHom K k M) v = w.left := by
    apply pullback.hom_ext
    · rw [baseChangePoint, pullback.lift_fst]
      exact hv.symm
    · rw [baseChangePoint, pullback.lift_snd]
      exact (Over.w w).symm
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change (w.left ≫ φ.left) ≫ SmoothProjCurve.baseChangeFst J k =
    baseChangePoint (IsScalarTower.toAlgHom K k M) v ≫ φ.left ≫
      Limits.pullback.fst J.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K k)))
  rw [hw]
  exact Category.assoc _ _ _

variable {E L : Type} [Field E] [Algebra K E] [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L]
  [IsScalarTower k (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L]

/-- **A morphism `X_k → J_k` is defined over the valuation ring of each place, with reduction its
value at the centre** (Proposition 7.2, layerfinite.tex l.94–99). Its generic value comes from a
point `y` of `J` over `𝒪_R`, and composed with any `k`-algebra map `𝒪_R → k`, `y` is the Abel
value at the centre of `R` (`AbelKummer.specializesAt_tensorCentre`). -/
theorem exists_basePoint_integers [IsAlgClosed k] {X : SmoothProjCurve K}
    (η : SAV.spec K E ⟶ X.toOver) (hL : TauCeti.IsFunctionField k L)
    (J : TauCeti.AlgebraicGeometry.AbelianVariety K) (φ : X.baseChange k ⟶ (J.baseChange k).toOver)
    (R : TauCeti.Place k L) [Algebra K L] [IsScalarTower K k L] [Algebra K R.integers]
    [IsScalarTower K k R.integers] :
    ∃ y : (ofTC J).Point R.integers,
      (ofTC J).map ((IsScalarTower.toAlgHom k R.integers L).restrictScalars K) y =
        basePoint J (tensorGenericPoint η ≫ φ) ∧
      ∀ r : R.integers →ₐ[k] k, (ofTC J).map (r.restrictScalars K) y =
        abelValue (ofTC J) φ (AlgHom.id K k) (tensorCentre η hL R) := by
  obtain ⟨x, hx, hr⟩ := AbelKummer.specializesAt_tensorCentre η hL (ofTC (J.baseChange k)) φ R
  refine ⟨basePoint J (Additive.toMul x), ?_, fun r ↦ ?_⟩
  · rw [map_basePoint]
    exact congrArg (fun z ↦ basePoint J (Additive.toMul z)) hx
  · rw [map_basePoint, ← basePoint_eq_abelValue]
    exact congrArg (fun z ↦ basePoint J (Additive.toMul z)) (hr r)

omit [IsFractionRing (k ⊗[K] E) L] in
/-- **The generic value read in a field** (Proposition 7.2, layerfinite.tex l.94–99): along a
`k`-embedding `j : L → M` restricting to `e : E → M`, the generic value of `φ : X_k → J_k` is the
Abel value at the point `Spec M → Spec E → X`. -/
theorem basePoint_specMap_tensorGenericPoint {X : SmoothProjCurve K}
    (η : SAV.spec K E ⟶ X.toOver) (J : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (φ : X.baseChange k ⟶ (J.baseChange k).toOver) {M : Type} [Field M] [Algebra k M]
    [Algebra K M] [IsScalarTower K k M] (j : L →ₐ[k] M) (e : E →ₐ[K] M)
    (he : ∀ x, j (inc (K := K) (E := E) k L x) = e x) :
    basePoint J ((SAV.specMap j ≫ tensorGenericPoint η) ≫ φ) =
      abelValue (ofTC J) φ (IsScalarTower.toAlgHom K k M) (SAV.specMap e ≫ η) := by
  refine basePoint_comp_eq_abelValue J φ _ _ ?_
  have hring : CommRingCat.ofHom (inc (K := K) (E := E) k L) ≫ CommRingCat.ofHom j.toRingHom =
      CommRingCat.ofHom e.toRingHom := by
    ext x
    exact he x
  rw [Over.comp_left, Category.assoc, tensorGenericPoint_left_fst, Over.comp_left,
    AV.specMap_left, AV.specMap_left, ← Spec.map_comp_assoc, hring]

end

end SectionConjecture.ConstantExtension
