import SectionConjecture.PartI.AbelianCovers
import SectionConjecture.PartI.DiagonalCentre
import SectionConjecture.PartI.IntrinsicDivisor
import SectionConjecture.PartI.LocalCovers

/-!
# The function field of the pullback of `[p^n]` by the Abel map

Draft §5, splitglobal.tex l.9–12: the covers `C_n` have geometric deck group `J_X[p^n]`. Over an
algebraically closed field `k` of constants, the pullback `X_k ×_{J,[p^n]} J`
(`LocalCover.cover`) is the cover of `X_k` whose function field is the fixed field of
`Δ_n = abelianLevel K F p n`, the maximal abelian extension of exponent `p^n` of `k(X)` that is
unramified everywhere.

* `constantCompositum k j`: the compositum `k · j(E)` in a field `T` containing `k`, for a
  `K`-embedding `j : E → T`;
* `baseChangeGenericPoint k j η`: for a generic point `η : Spec E → Y`, the generic point
  `Spec (k · j(E)) → Y_k`, through `k ⊗_K E → k · j(E)`;
* `geometricAbelianField K F k p n`: the fixed field of `Δ_n` in `Ω`, with the constants `k`;
* `exists_genericPoint_localCover` (**standard result**): a model of `X_k ×_{J,[p^n]} J` has a
  generic point `Spec (geometricAbelianField K F k p n) → C`, over the generic point of `X_k`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory SAV
open scoped TensorProduct

namespace SectionConjecture.Standard

section Compositum

variable {K E : Type} [Field K] [Field E] [Algebra K E] (k : Type) [Field k] [Algebra K k]
  {T : Type} [Field T] [Algebra K T] [Algebra k T] [IsScalarTower K k T]

/-- The compositum `k · j(E)` in `T`. -/
abbrev constantCompositum (j : E →ₐ[K] T) : IntermediateField k T :=
  IntermediateField.adjoin k (Set.range j)

/-- The multiplication map `k ⊗_K E → k · j(E)`. -/
def compositumTensorMap (j : E →ₐ[K] T) : k ⊗[K] E →ₐ[k] constantCompositum k j := by
  have : IsScalarTower K k (constantCompositum k j) := IsScalarTower.of_algebraMap_eq fun a ↦
    Subtype.ext (IsScalarTower.algebraMap_apply K k T a)
  let j' : E →ₐ[K] constantCompositum k j :=
    j.codRestrict ((constantCompositum k j).toSubalgebra.restrictScalars K) fun x ↦
      IntermediateField.subset_adjoin k _ ⟨x, rfl⟩
  exact Algebra.TensorProduct.lift (Algebra.ofId k _) j' fun _ _ ↦ mul_comm _ _

@[simp]
theorem compositumTensorMap_tmul (j : E →ₐ[K] T) (a : k) (x : E) :
    (compositumTensorMap k j (a ⊗ₜ[K] x) : T) = algebraMap k T a * j x :=
  rfl

/-- The generic point `Spec (k · j(E)) → Y_k` induced by `η : Spec E → Y`, through the
multiplication map `k ⊗_K E → k · j(E)`. -/
def baseChangeGenericPoint (j : E →ₐ[K] T) {Y : Over (Spec (.of K))} (η : spec K E ⟶ Y) :
    spec k (constantCompositum k j) ⟶ (baseChangeOver K k).obj Y :=
  Over.homMk (Spec.map (CommRingCat.ofHom (compositumTensorMap k j).toRingHom) ≫
    ConstantExtension.tensorToBaseChange η) (by
      rw [Category.assoc, ConstantExtension.tensorToBaseChange_over]
      change Spec.map (CommRingCat.ofHom (compositumTensorMap k j).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[K] E))) =
        Spec.map (CommRingCat.ofHom (algebraMap k (constantCompositum k j)))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact RingHom.ext fun a ↦ (compositumTensorMap k j).commutes a)

omit [Algebra K k] [IsScalarTower K k T] in
theorem constantCompositum_mono {E' : Type} [Field E'] [Algebra K E'] {i : E →ₐ[K] E'}
    {j : E' →ₐ[K] T} {j₀ : E →ₐ[K] T} (hj : ∀ x, j (i x) = j₀ x) :
    constantCompositum k j₀ ≤ constantCompositum k j := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨x, rfl⟩
  exact IntermediateField.subset_adjoin k _ ⟨i x, hj x⟩

/-- The base-changed generic point of a model of a curve function field is flat and a
monomorphism: `k · j(E)` is the fraction field of `k ⊗_K E`. -/
theorem baseChangeGenericPoint_flat_mono [CharZero K] [Algebra.IsAlgebraic K k]
    (hE : IsCurveFunctionField K E) (j : E →ₐ[K] T) {Y : Over (Spec (.of K))}
    (η : spec K E ⟶ Y) (hη : Flat η.left ∧ Mono η.left) :
    Flat (baseChangeGenericPoint k j η).left ∧ Mono (baseChangeGenericPoint k j η).left := by
  let B := constantCompositum k j
  let : Algebra (k ⊗[K] E) B := (compositumTensorMap k j).toAlgebra
  have : IsScalarTower k (k ⊗[K] E) B :=
    IsScalarTower.of_algebraMap_eq fun a ↦ ((compositumTensorMap k j).commutes a).symm
  have : IsFractionRing (k ⊗[K] E) B :=
    ConstantExtension.isFractionRing_tensor_of_adjoin hE j B rfl (compositumTensorMap k j)
      fun x ↦ (compositumTensorMap_tmul k j 1 x).trans (by rw [map_one, one_mul])
  exact ⟨ConstantExtension.tensorGenericPoint_flat (k := k) (L := B) η hη.1,
    ConstantExtension.tensorGenericPoint_mono (k := k) (L := B) η hη.2⟩

private theorem tensorToBaseChange_fst {A : Type} [CommRing A] [Algebra K A]
    {Y : Over (Spec (.of K))} (l : spec K A ⟶ Y) :
    ConstantExtension.tensorToBaseChange (k := k) l ≫
      Limits.pullback.fst Y.hom (Spec.map (CommRingCat.ofHom (algebraMap K k))) =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := K) (A := k) (B := A)).toRingHom) ≫ l.left := by
  simp only [ConstantExtension.tensorToBaseChange, Over.pullback_map_left, Category.assoc,
    Limits.pullback.lift_fst, SAV.spec, Over.mk_hom, Limits.pullbackSymmetry_hom_comp_fst_assoc,
    pullbackSpecIso_inv_snd_assoc]
  rfl

private theorem tensorToBaseChange_comp {A B : Type} [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] (f : A →ₐ[K] B) {Y : Over (Spec (.of K))} (l : spec K A ⟶ Y) :
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id k k) f).toRingHom) ≫
        ConstantExtension.tensorToBaseChange l =
          ConstantExtension.tensorToBaseChange (k := k) (specMap f ≫ l) := by
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, tensorToBaseChange_fst, tensorToBaseChange_fst, Over.comp_left]
    change Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id k k) f).toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := K) (A := k) (B := A)).toRingHom) ≫ l.left =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := K) (A := k) (B := B)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom) ≫ l.left
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    rfl
  · change _ ≫ ((baseChangeOver K k).obj Y).hom =
      ConstantExtension.tensorToBaseChange (specMap f ≫ l) ≫ ((baseChangeOver K k).obj Y).hom
    rw [Category.assoc, ConstantExtension.tensorToBaseChange_over,
      ConstantExtension.tensorToBaseChange_over]
    change Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id k k) f).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[K] A))) =
        Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[K] B)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun u : CommRingCat.of k ⟶ CommRingCat.of (k ⊗[K] B) ↦ Spec.map u)
      (CommRingCat.hom_ext (RingHom.ext fun c ↦
        (Algebra.TensorProduct.map (AlgHom.id k k) f).commutes c))

/-- The base-changed generic points are compatible with morphisms of models: if
`η ≫ g = Spec(i) ≫ η₀`, then the same holds after base change to `k`, with the inclusion
`k · j₀(E) ⊆ k · j(E')`. -/
theorem baseChangeGenericPoint_comp {E' : Type} [Field E'] [Algebra K E'] (i : E →ₐ[K] E')
    (j : E' →ₐ[K] T) (j₀ : E →ₐ[K] T) (hj : ∀ x, j (i x) = j₀ x) {Y Z : Over (Spec (.of K))}
    (η : spec K E' ⟶ Y) (g : Y ⟶ Z) (η₀ : spec K E ⟶ Z) (h : η ≫ g = specMap i ≫ η₀) :
    baseChangeGenericPoint k j η ≫ (baseChangeOver K k).map g =
      specMap (IntermediateField.inclusion (constantCompositum_mono k hj)) ≫
        baseChangeGenericPoint k j₀ η₀ := by
  have hring : (compositumTensorMap k j).toRingHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k k) i).toRingHom =
      (IntermediateField.inclusion (constantCompositum_mono k hj)).toRingHom.comp
        (compositumTensorMap k j₀).toRingHom := by
    refine RingHom.ext fun z ↦ ?_
    induction z with
    | tmul a x =>
      apply Subtype.ext
      simp [hj]
    | add x y hx hy => simp only [map_add, hx, hy]
  ext1
  change (Spec.map (CommRingCat.ofHom (compositumTensorMap k j).toRingHom) ≫
      ConstantExtension.tensorToBaseChange η) ≫ ((baseChangeOver K k).map g).left =
    Spec.map (CommRingCat.ofHom (IntermediateField.inclusion
      (constantCompositum_mono k hj)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (compositumTensorMap k j₀).toRingHom) ≫
        ConstantExtension.tensorToBaseChange η₀
  have hnat : ConstantExtension.tensorToBaseChange (k := k) η ≫ ((baseChangeOver K k).map g).left =
      ConstantExtension.tensorToBaseChange (k := k) (η ≫ g) := by
    simp only [ConstantExtension.tensorToBaseChange, Category.assoc, ← Over.comp_left,
      ← Functor.map_comp]
  rw [Category.assoc, hnat, h, ← tensorToBaseChange_comp, ← Category.assoc, ← Spec.map_comp,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    hring]

end Compositum

variable (K F : Type) [Field K] [Field F] [Algebra K F]

/-- The fixed field in `Ω` of `Δ_n = abelianLevel K F p n`, as a field over the constants `k`:
the maximal abelian extension of exponent `p^n` of `k(X)` unramified at every place. -/
abbrev geometricAbelianField (k : Type) [Field k] [Algebra k (Ω F)] (p n : ℕ) :
    IntermediateField k (Ω F) :=
  IntermediateField.adjoin k (IntermediateField.fixedField
    ((abelianLevel K F p n).comap (QuotientGroup.mk' (inertiaKernel K F))) : Set (Ω F))

variable {K F}

/-- `k(X) ⊆ geometricAbelianField K F k p n`. -/
theorem constantCompositum_le_geometricAbelianField (k : Type) [Field k] [Algebra K k]
    [Algebra k (Ω F)] [IsScalarTower K k (Ω F)] (p n : ℕ) :
    constantCompositum k (IsScalarTower.toAlgHom K F (Ω F)) ≤ geometricAbelianField K F k p n := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨x, rfl⟩
  refine IntermediateField.subset_adjoin k _ ?_
  exact (IntermediateField.fixedField _).algebraMap_mem x

/-- **Standard result.** Let `K` be a field of characteristic zero, `F/K` a curve function
field with a model `X` (`ηX` the generic point), `𝒥` a coherent Abel–Jacobi system of `X`, and
`k` an algebraic closure of `K` embedded in `Ω` over `K`. Then for `x₀ ∈ X(k)` every model `P` of
the pullback `X_k ×_{J,[p^n]} J` of multiplication by `p^n` by the Abel map at `x₀`
(`LocalCover.cover`, a curve by `LocalCover.exists_smoothProjCurve`) has a generic point
`Spec M → P` lying over the generic point `Spec (k·F) → X_k` (`baseChangeGenericPoint`), where
`M = geometricAbelianField K F k p n` is the fixed field in `Ω` of `Δ_n = abelianLevel K F p n`.
That is, `k(P) ≅ M` over `k(X) = k·F` (draft §5, splitglobal.tex l.9–12, "covers `C_n` with
geometric deck group `J_X[p^n]`"). Needs further decomposition.

The fixed field of the inertia kernel is the maximal extension of `F` in `Ω` unramified at every
place of `F/K`, and `Δ = ker pi1Res` is its Galois group over `k·F`, that is `π₁(X_k)`
(A. Grothendieck, SGA 1, Exposé V, Proposition 8.2; `k·F/F` is unramified). So `M`, the fixed
field of the closed subgroup generated by the commutators and `p^n`-th powers of `Δ`, is the
maximal abelian extension of `k(X)` of exponent dividing `p^n` unramified at every place. By
S. Lang, *Abelian varieties*, Interscience, 1959, Chapter VI, Theorem 3, and J.-P. Serre,
*Algebraic groups and class fields*, Springer, 1988, Chapter VI, Proposition 9, every abelian
unramified cover of `X_k` is the pullback by the Abel map of an isogeny `J' → J`, and such a
pullback is connected since the Abel map induces `π₁(X_k)^{ab} ≅ π₁(J)`. Multiplication by
`N = p^n` factors through every isogeny whose kernel is killed by `N`, so `P → X_k`, a connected
Galois cover with group `J[N]`, is the maximal abelian unramified cover of exponent dividing `N`.
So `k(P)` is a Galois extension of `k(X)` with the same characterization as
`M`, and any `k(X)`-embedding `k(P) → Ω` has image `M`. For `g = 0`, `J = 0`, `P = X_k` and
`M = k·F`.

Searched Mathlib, TauCeti and openai/math: none of them has étale covers of curves in terms of
their function fields, the Galois description of `π₁`, or the abelian covers of a curve as
pullbacks from its Jacobian. -/
theorem exists_genericPoint_localCover [CharZero K] (hF : IsCurveFunctionField K F)
    (X : SmoothProjCurve K) (ηX : spec K F ⟶ X.toOver) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (𝒥 : X.AbelJacobiSystem) (k : Type) [Field k] [IsAlgClosed k] [Algebra K k]
    [Algebra.IsAlgebraic K k] [Algebra k (Ω F)] [IsScalarTower K k (Ω F)] (x₀ : X.Point k)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (P : SmoothProjCurve k)
    (e : P.toOver ≅ LocalCover.cover 𝒥 x₀ (p ^ n)) :
    ∃ ηP : spec k (geometricAbelianField K F k p n) ⟶ P.toOver, Flat ηP.left ∧ Mono ηP.left ∧
      ηP ≫ e.hom ≫ LocalCover.toCurve 𝒥 x₀ (p ^ n) =
        specMap (IntermediateField.inclusion
          (constantCompositum_le_geometricAbelianField k p n)) ≫
          baseChangeGenericPoint k (IsScalarTower.toAlgHom K F (Ω F)) ηX := by
  sorry

end SectionConjecture.Standard
