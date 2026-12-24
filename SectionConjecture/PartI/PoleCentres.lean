import SectionConjecture.Standard.AbelJacobiTheorem
import SectionConjecture.PartI.ConstantSpaces
import SectionConjecture.Standard.PicardDivisible
import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
import TauCeti.FieldTheory.FunctionField.Place.Degree

/-!
# Centres of the poles of a function after extending the constants

Let `X/K` be a smooth projective curve with generic point `η : Spec E → X`, `k/K` algebraically
closed and `L = Frac(k ⊗_K E)`. For `x ∈ E`, a pole `R` of `1 ⊗ x` in `L` has its centre
`z_R ∈ X(k)` (`ConstantExtension.tensorCentre`) over a pole of `x` on `X`, a closed point with
residue field finite over `K`. So the centre is defined over the algebraic closure of `K` in `k`:
for any `K`-embedding `κ : K̄ → k`, `z_R = κ ∘ q_R` with `q_R ∈ X(K̄)`
(`exists_tensorCentre_eq_specMap_comp`).

The file also extends `abelValue_abelJacobi_baseChange` from endomorphisms of `k` to embeddings
`L → k` of any field (`abelValue_abelJacobi_baseChange_of_algHom`), and computes an Abel–Jacobi
value `AJ_{κ q}(η_ι)` based at a point over `K̄` from the generic Abel value
(`abelValue_basePoint_eq`).

These are the inputs of `exists_normalizedAbel_eq` in `PartI/NormalizedAbel.lean`.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SAV ConstantExtension
open scoped TensorProduct

/-- A `K`-embedding into `k` of an algebraic extension `A` of `K` factors through any
`K`-embedding `κ : K̄ → k`: the image of `a ∈ A` is a root of the minimal polynomial of `a`,
which splits in `K̄`. -/
theorem exists_algHom_comp_eq {K A k : Type*} [Field K] [Field A] [Algebra K A]
    [Algebra.IsAlgebraic K A] [Field k] [Algebra K k] (κ : AlgebraicClosure K →ₐ[K] k)
    (ρ : A →ₐ[K] k) : ∃ σ : A →ₐ[K] AlgebraicClosure K, κ.comp σ = ρ := by
  have hmem (a : A) : ρ a ∈ κ.fieldRange := by
    have h0 : (minpoly K a).map (algebraMap K (AlgebraicClosure K)) ≠ 0 :=
      Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral a))
    obtain ⟨b, hb⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot h0 (i := κ.toRingHom)
      (x := ρ a) (by
        rw [Polynomial.map_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, Polynomial.IsRoot,
          Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])
    exact ⟨b, hb⟩
  let e := AlgEquiv.ofInjectiveField κ
  refine ⟨e.symm.toAlgHom.comp (ρ.codRestrict κ.fieldRange.toSubalgebra hmem), ?_⟩
  ext a
  exact congrArg Subtype.val (e.apply_symm_apply ⟨ρ a, hmem a⟩)

/-- The function field of a smooth projective curve, given by its generic point
`η : Spec E → X`, is an algebraic function field of one variable over `K`. -/
theorem isFunctionField_of_genericPoint {K E : Type} [Field K] [Field E] [Algebra K E]
    (X : SmoothProjCurve K) (η : spec K E ⟶ X.toOver) (hflat : Flat η.left)
    (hmono : Mono η.left) : TauCeti.IsFunctionField K E := by
  let : X.toOver.left.Over (Spec (.of K)) := ⟨X.toOver.hom⟩
  have : AlgebraicGeometry.IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : LocallyOfFiniteType (X.toOver.left ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType X.toOver.hom)
  obtain ⟨t⟩ := JacobianGenus.exists_genericEquiv (K := K) (E := E) η.left η.w
  have : Algebra.EssFiniteType K E := .of_surjective t.symm.toAlgHom t.symm.surjective
  have h : TauCeti.IsFunctionField K X.toOver.left.functionField :=
    (TauCeti.AlgebraicGeometry.isFunctionField_functionField_iff (X := X.toOver.left) K).mpr
      X.dim_eq_one
  exact TauCeti.isFunctionField_iff_trdeg_eq_one.mpr (t.trdeg_eq.trans h.trdeg_eq_one)

section Centre

variable {K E k L : Type} [Field K] [Field E] [Algebra K E] [Field k] [Algebra K k]
  [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L]
  [IsFractionRing (k ⊗[K] E) L]

omit [IsFractionRing (k ⊗[K] E) L] in
/-- The inclusion `E → L` restricts to `K → k` on the constants. -/
theorem inc_algebraMap_eq (c : K) :
    inc (K := K) k L (algebraMap K E c) = algebraMap k L (algebraMap K k c) := by
  change algebraMap (k ⊗[K] E) L (Algebra.TensorProduct.includeRight (algebraMap K E c)) = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K k (k ⊗[K] E),
    ← IsScalarTower.algebraMap_apply k (k ⊗[K] E) L]

omit [IsFractionRing (k ⊗[K] E) L] in
/-- **The centres of the poles of a function of `E` are defined over `K̄`.** Let `R` be a place
of `L/k` at which `1 ⊗ x` is not integral, and `κ : K̄ → k` a `K`-embedding. Then the centre of
`R` is `Spec k → Spec K̄ → X` for a point `q ∈ X(K̄)`.

`O_R ∩ E` is a valuation ring of `E/K` without `x`, so it is the valuation ring `O_P` of a place
`P` of `E/K` (`TauCeti.Place.ofValuationSubring`), whose residue field is finite over `K`. The
lift `Spec O_P → X` of `η` (valuative criterion), restricted along `O_P → O_R`, lifts the generic
point of `X_k`; by uniqueness (`valuativeLift_unique`) it is the lift defining the centre of `R`
(`tensorCentre_left_eq`). The residue map `O_R → k` restricted to `O_P` is local, so it factors
through the residue field of `P`, and that embedding factors through `κ`
(`exists_algHom_comp_eq`). -/
theorem exists_tensorCentre_eq_specMap_comp [IsAlgClosed k] {X : SmoothProjCurve K}
    (η : spec K E ⟶ X.toOver) (hE : TauCeti.IsFunctionField K E)
    (hL : TauCeti.IsFunctionField k L) (κ : AlgebraicClosure K →ₐ[K] k)
    (R : TauCeti.Place k L) {x : E} (hx : inc (K := K) k L x ∉ R.integers) :
    ∃ q : spec K (AlgebraicClosure K) ⟶ X.toOver, tensorCentre η hL R = specMap κ ≫ q := by
  -- the place `P` of `E/K` below `R`
  have hk (c : K) : algebraMap K E c ∈ R.integers.comap (inc (K := K) k L) := by
    rw [ValuationSubring.mem_comap, inc_algebraMap_eq]
    exact (algebraMap k R.integers (algebraMap K k c)).2
  have hW : R.integers.comap (inc (K := K) k L) ≠ ⊤ := fun h ↦
    hx (ValuationSubring.mem_comap.mp (h.symm ▸ ValuationSubring.mem_top x))
  let P := TauCeti.Place.ofValuationSubring hE hk hW
  have hP (w : E) : w ∈ P.integers ↔ inc (K := K) k L w ∈ R.integers := by
    rw [TauCeti.Place.integers_ofValuationSubring, ValuationSubring.mem_comap]
  have : IsProper (X.baseChange k).hom := (X.baseChangeModel k).proper
  obtain ⟨lP, hlP⟩ := exists_valuativeLift P.integers η
  obtain ⟨l, hl⟩ := exists_valuativeLift R.integers (tensorGenericPoint (k := k) (L := L) η)
  -- the inclusion `O_P → O_R`, a local homomorphism
  let j : P.integers →+* R.integers :=
    ((inc (K := K) k L).comp (algebraMap P.integers E)).codRestrict R.integers
      fun w ↦ (hP w).mp w.2
  have hjK (c : K) : j (algebraMap K P.integers c) =
      algebraMap k R.integers (algebraMap K k c) :=
    Subtype.ext (inc_algebraMap_eq c)
  have hjloc : IsLocalHom j := by
    refine ⟨fun w hw ↦ ?_⟩
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have hu' : (u : L) * inc (K := K) k L (w : E) = 1 := congrArg Subtype.val hu
    have hw0 : (w : E) ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero, mul_zero] at hu'
      exact zero_ne_one hu'
    have hinv : (w : E)⁻¹ ∈ P.integers := by
      rw [hP, map_inv₀, ← eq_inv_of_mul_eq_one_left hu']
      exact u.2
    exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hw0))
  -- the lift over `O_P`, restricted to `O_R`, as a point of `X_k`
  have hcond : (Spec.map (CommRingCat.ofHom j) ≫ lP.left) ≫ X.toOver.hom =
      (spec k R.integers).hom ≫ (spec K k).hom := by
    rw [Category.assoc, Over.w lP]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext c
    exact congrArg Subtype.val (hjK c)
  let l' : spec k R.integers ⟶ X.baseChange k :=
    Over.homMk (pullback.lift (Spec.map (CommRingCat.ofHom j) ≫ lP.left)
      (spec k R.integers).hom hcond) (pullback.lift_snd _ _ _)
  have hl'fst : l'.left ≫ pullback.fst X.toOver.hom (spec K k).hom =
      Spec.map (CommRingCat.ofHom j) ≫ lP.left :=
    pullback.lift_fst _ _ _
  have hl' : specMap (IsScalarTower.toAlgHom k R.integers L) ≫ l' =
      tensorGenericPoint (k := k) (L := L) η := by
    ext1
    apply pullback.hom_ext
    · have hη : (specMap (IsScalarTower.toAlgHom K P.integers E)).left ≫ lP.left = η.left :=
        congrArg Over.Hom.left hlP
      change (specMap (IsScalarTower.toAlgHom k R.integers L)).left ≫ l'.left ≫
          pullback.fst X.toOver.hom (spec K k).hom =
        (tensorGenericPoint (k := k) (L := L) η).left ≫ pullback.fst X.toOver.hom (spec K k).hom
      rw [hl'fst, tensorGenericPoint_left_fst, ← hη]
      change Spec.map (CommRingCat.ofHom (algebraMap R.integers L)) ≫
          Spec.map (CommRingCat.ofHom j) ≫ lP.left =
        Spec.map (CommRingCat.ofHom (inc (K := K) k L)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap P.integers E)) ≫ lP.left
      rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      rfl
    · exact (Over.w (specMap (IsScalarTower.toAlgHom k R.integers L) ≫ l')).trans
        (Over.w (tensorGenericPoint (k := k) (L := L) η)).symm
  have hll' : l = l' := valuativeLift_unique R.integers (hl.trans hl'.symm)
  -- the residue map of `O_R`, restricted to `O_P`
  obtain ⟨r, hr⟩ := exists_isLocalHom_residue hL R
  let ρ₀ : P.integers →ₐ[K] k :=
    { toRingHom := r.toRingHom.comp j
      commutes' := fun c ↦ by
        change r (j (algebraMap K P.integers c)) = algebraMap K k c
        rw [hjK, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] }
  have hρ₀ : IsLocalHom ρ₀.toRingHom := by
    have : IsLocalHom r.toRingHom := hr
    exact RingHom.isLocalHom_comp r.toRingHom j
  -- it factors through the residue field of `P`, finite over `K`, and then through `κ`
  have : FiniteDimensional K P.ResidueField := P.finiteDimensional_residueField hE
  let res : P.integers →ₐ[K] P.ResidueField :=
    { toRingHom := IsLocalRing.residue P.integers
      commutes' := fun _ ↦ rfl }
  let ρ : P.ResidueField →ₐ[K] k :=
    { toRingHom := IsLocalRing.ResidueField.lift ρ₀.toRingHom
      commutes' := fun c ↦ by
        change IsLocalRing.ResidueField.lift ρ₀.toRingHom
          (IsLocalRing.residue P.integers (algebraMap K P.integers c)) = _
        rw [IsLocalRing.ResidueField.lift_residue_apply]
        exact ρ₀.commutes c }
  obtain ⟨σ, hσ⟩ := exists_algHom_comp_eq κ ρ
  have hcomp : κ.comp (σ.comp res) = ρ₀ := by
    rw [← AlgHom.comp_assoc, hσ]
    ext w
    exact IsLocalRing.ResidueField.lift_residue_apply ρ₀.toRingHom w
  refine ⟨specMap (σ.comp res) ≫ lP, ?_⟩
  rw [← Category.assoc, ← specMap_comp, hcomp]
  ext1
  rw [tensorCentre_left_eq η hL R l hl r hr, hll', hl'fst, Over.comp_left]
  change Spec.map (CommRingCat.ofHom r.toRingHom) ≫ Spec.map (CommRingCat.ofHom j) ≫ lP.left =
    Spec.map (CommRingCat.ofHom ρ₀.toRingHom) ≫ lP.left
  rw [← Spec.map_comp_assoc]
  rfl

end Centre

section AbelValue

variable {K : Type} [Field K] {k : Type} [Field k] [Algebra K k] {X : SmoothProjCurve K}

/-- A point of `X_L` along `i : L → k` is the point of `X_k` along the identity, moved by the
projection `X_k → X_L`. -/
theorem baseChangePoint_eq_comp_baseChangeProj_of_algHom {L : Type} [Field L] [Algebra K L]
    (i : L →ₐ[K] k) (w : spec K k ⟶ X.toOver) :
    baseChangePoint i w =
      baseChangePoint (AlgHom.id K k) w ≫ SmoothProjCurve.baseChangeProj X.toOver i := by
  apply pullback.hom_ext
  · simp only [baseChangePoint, SmoothProjCurve.baseChangeProj, pullback.map, Category.assoc,
      pullback.lift_fst, Category.comp_id]
  · simp only [baseChangePoint, SmoothProjCurve.baseChangeProj, pullback.map, Category.assoc,
      pullback.lift_snd, pullback.lift_snd_assoc, specMap_id, Over.id_left]
    rfl

/-- The Abel–Jacobi value at `w ∈ X(k)` along an embedding `i : L → k`, based at `q ∈ X(L)`, is
the one along the identity, based at the image `i(q) ∈ X(k)` (`abelJacobi_baseChange`). This
extends `abelValue_abelJacobi_baseChange` from endomorphisms of `k` to any field `L`. -/
theorem abelValue_abelJacobi_baseChange_of_algHom (𝒥 : X.AbelJacobiSystem) {L : Type} [Field L]
    [Algebra K L] (i : L →ₐ[K] k) (q : spec K L ⟶ X.toOver) (w : spec K k ⟶ X.toOver) :
    abelValue (ofTC 𝒥.J) (𝒥.abelJacobi L (X.rationalPointOfSpec q)) i w =
      abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec (specMap i ≫ q)))
        (AlgHom.id K k) w := by
  have hy : (X.rationalPointOfSpec (specMap i ≫ q)).left ≫
      SmoothProjCurve.baseChangeProj X.toOver i =
        Spec.map (CommRingCat.ofHom i.toRingHom) ≫ (X.rationalPointOfSpec q).left := by
    rw [SmoothProjCurve.rationalPointOfSpec_left, SmoothProjCurve.rationalPointOfSpec_left,
      ← baseChangePoint_eq_comp_baseChangeProj_of_algHom]
    apply pullback.hom_ext
    · simp only [baseChangePoint, Category.assoc, pullback.lift_fst, Over.comp_left]
      rfl
    · simp only [baseChangePoint, Category.assoc, pullback.lift_snd, specMap_id, Over.id_left]
      rfl
  have h := 𝒥.abelJacobi_baseChange L k i _ _ hy
  apply congrArg Additive.ofMul
  ext1
  simp only [baseChangeValue, Over.homMk_left]
  rw [baseChangePoint_eq_comp_baseChangeProj_of_algHom, Category.assoc]
  exact congrArg (baseChangePoint (AlgHom.id K k) w ≫ ·) h

/-- An Abel–Jacobi value of a point at itself vanishes. -/
theorem abelValue_abelJacobi_self (𝒥 : X.AbelJacobiSystem) (w : spec K k ⟶ X.toOver) :
    abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec w)) (AlgHom.id K k) w = 0 := by
  have h := abelValue_abelJacobi_translate 𝒥 w w w
  rwa [sub_self] at h

/-- **An Abel–Jacobi value based at a point over `K̄`.** For `ι : E → k`, the point
`η_ι = η ∘ Spec ι ∈ X(k)`, a `K`-embedding `κ : K̄ → k` and `q, q₀ ∈ X(K̄)`:
`AJ_{κ q}(η_ι) = -AJ_{η}(κ q₀) - κ(AJ_{q₀}(q))`, where `AJ_η` is the generic Abel map
(`JacobianData.genericAbel`) along `ι`. Changing base points translates
(`abelValue_abelJacobi_translate`), and Abel–Jacobi maps commute with base change along `ι` and
`κ` (`abelValue_abelJacobi_baseChange_of_algHom`). -/
theorem abelValue_basePoint_eq {E : Type} [Field E] [Algebra K E] (𝒥 : X.AbelJacobiSystem)
    (η : spec K E ⟶ X.toOver) (ι : E →ₐ[K] k) (κ : AlgebraicClosure K →ₐ[K] k)
    (q₀ q : spec K (AlgebraicClosure K) ⟶ X.toOver) :
    abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec (specMap κ ≫ q)))
        (AlgHom.id K k) (specMap ι ≫ η) =
      -abelValue (ofTC 𝒥.J) (𝒥.genericAbel η) ι (specMap κ ≫ q₀) -
        (ofTC 𝒥.J).map κ (abelValue (ofTC 𝒥.J)
          (𝒥.abelJacobi (AlgebraicClosure K) (X.rationalPointOfSpec q₀))
          (AlgHom.id K (AlgebraicClosure K)) q) := by
  have h₁ := abelValue_abelJacobi_translate 𝒥 (specMap κ ≫ q₀) (specMap κ ≫ q) (specMap ι ≫ η)
  have h₂ := abelValue_abelJacobi_translate 𝒥 (specMap ι ≫ η) (specMap κ ≫ q₀) (specMap ι ≫ η)
  have h₃ : abelValue (ofTC 𝒥.J) (𝒥.genericAbel η) ι (specMap κ ≫ q₀) =
      abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec (specMap ι ≫ η)))
        (AlgHom.id K k) (specMap κ ≫ q₀) :=
    abelValue_abelJacobi_baseChange_of_algHom 𝒥 ι η (specMap κ ≫ q₀)
  have h₄ := map_abelValue (ofTC 𝒥.J)
    (𝒥.abelJacobi (AlgebraicClosure K) (X.rationalPointOfSpec q₀))
    (AlgHom.id K (AlgebraicClosure K)) κ κ (AlgHom.comp_id _) q
  rw [abelValue_abelJacobi_baseChange_of_algHom 𝒥 κ q₀ (specMap κ ≫ q)] at h₄
  rw [h₁, h₂, abelValue_abelJacobi_self, h₃, h₄]
  abel

end AbelValue

end SectionConjecture
