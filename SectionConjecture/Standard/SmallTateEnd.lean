import SectionConjecture.Standard.TateLogarithms
import SectionConjecture.Standard.Faltings
import SectionConjecture.Standard.Endomorphisms
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import SectionConjecture.Foundations.AbVarBridge
import TauCeti.AlgebraicGeometry.GroupScheme.CentralIsogeny.BaseChange

/-!
# Faltings semisimplicity on the small Tate subgroup
-/

namespace SectionConjecture.Standard

noncomputable section

open SAV TauCeti LogBound.FixedField CompactRoots
open OAI.NumberTheory.Transcendence
open scoped TensorProduct

variable {F : Type} [Field F] (A : SAV.AbVar F) (ℓ : ℕ) [Fact ℓ.Prime]

private theorem isOpen_integralTateRep_cong_sq [CharZero F] :
    IsOpen {γ : Gal(AlgebraicClosure F / F) |
      Cong (ℓ ^ 2) 1 (integralTateRep A ℓ γ)} := by
  classical
  let R := Module.End ℤ_[ℓ] (TateModule ℓ (A.Point (AlgebraicClosure F)))
  obtain ⟨d, hd⟩ := AV.tate_card A (AlgebraicClosure F) ℓ
  have : Module.Finite ℤ_[ℓ] (TateModule ℓ (A.Point (AlgebraicClosure F))) :=
    TateModule.finite_of_natCard hd
  have : Module.Finite ℤ_[ℓ] R := inferInstanceAs (Module.Finite ℤ_[ℓ] (Module.End ℤ_[ℓ] _))
  obtain ⟨S, hS⟩ := CompactRoots.exists_finset_residues (p := ℓ) R
  let c (s : S × S) : R := s.1.val + ℓ • s.2.val
  let I := {s : S × S // ¬ Cong (ℓ ^ 2) 1 (c s)}
  let D (s : I) := {γ : Gal(AlgebraicClosure F / F) |
    Cong (ℓ ^ 2) (c s.val) (integralTateRep A ℓ γ)}
  have hres (a : R) : ∃ s : S × S, Cong (ℓ ^ 2) (c s) a := by
    obtain ⟨s, hs, b, hb⟩ := hS a
    obtain ⟨t, ht, v, rfl⟩ := hS b
    refine ⟨(⟨s, hs⟩, ⟨t, ht⟩), v, ?_⟩
    rw [hb]
    change s + ℓ • (t + ℓ • v) = (s + ℓ • t) + ℓ ^ 2 • v
    rw [smul_add, add_assoc, pow_two, mul_smul]
  have he : {γ : Gal(AlgebraicClosure F / F) |
      Cong (ℓ ^ 2) 1 (integralTateRep A ℓ γ)}ᶜ = ⋃ s : I, D s := by
    ext γ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, D]
    constructor
    · intro h
      obtain ⟨s, hs⟩ := hres (integralTateRep A ℓ γ)
      exact ⟨⟨s, fun hs' ↦ h (hs'.trans hs)⟩, hs⟩
    · rintro ⟨s, hs⟩ h
      exact s.property (h.trans hs.symm)
  rw [← isClosed_compl_iff, he]
  exact isClosed_iUnion_of_finite fun s ↦ isClosed_integralTateRep_cong A ℓ (c s.val) 2

/-- The subgroup acting as the identity on the integral Tate module modulo `ℓ²`. -/
def smallTateSubgroup [CharZero F] : OpenSubgroup (Gal(AlgebraicClosure F / F)) where
  carrier := {γ | Cong (ℓ ^ 2) 1 (integralTateRep A ℓ γ)}
  one_mem' := by
    change Cong (ℓ ^ 2) 1 (integralTateRep A ℓ 1)
    rw [map_one]
    exact Cong.refl _ _
  mul_mem' {γ δ} hγ hδ := by
    change Cong (ℓ ^ 2) 1 (integralTateRep A ℓ (γ * δ))
    rw [map_mul]
    exact hγ.trans (by simpa only [mul_one] using hδ.mul_left (integralTateRep A ℓ γ))
  inv_mem' {γ} hγ := by
    change Cong (ℓ ^ 2) 1 (integralTateRep A ℓ γ⁻¹)
    have h := hγ.symm.mul_left (integralTateRep A ℓ γ⁻¹)
    rwa [← map_mul, inv_mul_cancel, map_one, mul_one] at h
  isOpen' := isOpen_integralTateRep_cong_sq A ℓ

/-- The small Tate subgroup is compact in the Krull topology. -/
theorem isCompact_smallTateSubgroup [CharZero F] :
    IsCompact (smallTateSubgroup A ℓ : Set (Gal(AlgebraicClosure F / F))) :=
  (smallTateSubgroup A ℓ).isClosed.isCompact

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry
section BaseChange

open scoped CategoryTheory.MonObj

variable {E L : Type} [Field E] [Field L]
  [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]

private def specTowerIso : spec F L ≅ (Over.map (spec F E).hom).obj (spec E L) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ ((spec E L).hom ≫ (spec F E).hom) = (spec F L).hom
    rw [Category.id_comp]
    exact (specMap (IsScalarTower.toAlgHom F E L)).w)

private def precomposeIsoMulEquiv {S : Scheme.{0}} {U V Z : Over S} [GrpObj Z]
    (e : U ≅ V) : (V ⟶ Z) ≃* (U ⟶ Z) where
  toFun x := e.hom ≫ x
  invFun x := e.inv ≫ x
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := MonObj.comp_mul _ _ _

private def baseChangePointEquiv :
    (ofTC (A.toTC.baseChange E)).Point L ≃+ A.Point L :=
  ((TauCeti.GroupScheme.baseChangePointMulEquiv (spec F E).hom (Grp.mk A.sch)
    (spec E L)).trans
      (precomposeIsoMulEquiv (specTowerIso (F := F) (E := E) (L := L)))).toAdditive

private theorem baseChangePointEquiv_apply_left (x : (ofTC (A.toTC.baseChange E)).Point L) :
    (Additive.toMul (baseChangePointEquiv A x)).left =
      (Additive.toMul x).left ≫ pullback.fst A.sch.hom (spec F E).hom := by
  change 𝟙 (Spec (.of L)) ≫ ((Additive.toMul x).left ≫
    pullback.fst A.sch.hom (spec F E).hom) = _
  rw [Category.id_comp]

private theorem baseChangePointEquiv_map (f : L →ₐ[E] L) (x : (ofTC (A.toTC.baseChange E)).Point L) :
    baseChangePointEquiv A ((ofTC (A.toTC.baseChange E)).map f x) =
      A.map (f.restrictScalars F) (baseChangePointEquiv A x) := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [baseChangePointEquiv_apply_left]
  change ((specMap f).left ≫ (Additive.toMul x).left) ≫ pullback.fst A.sch.hom (spec F E).hom =
    (specMap (f.restrictScalars F)).left ≫ (Additive.toMul (baseChangePointEquiv A x)).left
  rw [baseChangePointEquiv_apply_left]
  exact Category.assoc (specMap f).left (Additive.toMul x).left
    (pullback.fst A.sch.hom (spec F E).hom)

end BaseChange

private def integralTatePointEquiv {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) : TateModule ℓ G ≃ₗ[ℤ_[ℓ]] TateModule ℓ H where
  toLinearMap := TateModule.mapLinearMap e.toAddMonoidHom
  invFun := TateModule.mapLinearMap e.symm.toAddMonoidHom
  left_inv x := TateModule.ext fun n ↦ Subtype.ext (e.symm_apply_apply (TateModule.proj n x).val)
  right_inv x := TateModule.ext fun n ↦ Subtype.ext (e.apply_symm_apply (TateModule.proj n x).val)

private def rationalTatePointEquiv {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) :
    (ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ G) ≃ₗ[ℚ_[ℓ]] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] TateModule ℓ H) :=
  (integralTatePointEquiv ℓ e).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _

private theorem rationalTatePointEquiv_intertwines {E L : Type} [Field E] [Field L]
    [Algebra F L] [Algebra E L] (B : SAV.AbVar E) (e : B.Point L ≃+ A.Point L)
    (f : AddMonoid.End (B.Point L)) (g : AddMonoid.End (A.Point L)) (h : ∀ x, e (f x) = g (e x))
    (v : V B L ℓ) :
    rationalTatePointEquiv ℓ e (linear B L ℓ f v) =
      linear A L ℓ g (rationalTatePointEquiv ℓ e v) := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r x =>
    change r ⊗ₜ[ℤ_[ℓ]] (TateModule.mapLinearMap e.toAddMonoidHom (TateModule.mapLinearMap f x)) =
      r ⊗ₜ[ℤ_[ℓ]] (TateModule.mapLinearMap g (TateModule.mapLinearMap e.toAddMonoidHom x))
    exact congrArg (fun z ↦ r ⊗ₜ[ℤ_[ℓ]] z) (TateModule.ext fun n ↦
      Subtype.ext (h (TateModule.proj n x).val))

private theorem isSemisimpleModule_of_equivariant_equiv
    {k V W G H : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : G → Module.End k V) (σ : H → Module.End k W) (u : G ≃ H) (e : V ≃ₗ[k] W)
    (h : ∀ g x, e (ρ g x) = σ (u g) (e x))
    (hs : IsSemisimpleModule (Algebra.adjoin k (Set.range ρ)) V) :
    IsSemisimpleModule (Algebra.adjoin k (Set.range σ)) W := by
  let R := Algebra.adjoin k (Set.range ρ)
  let S := Algebra.adjoin k (Set.range σ)
  let f := e.conjAlgEquiv k
  have hf (g : G) : f (ρ g) = σ (u g) := by
    ext y
    change e (ρ g (e.symm y)) = σ (u g) y
    rw [h, e.apply_symm_apply]
  have heq : R.map f.toAlgHom = S := by
    change (Algebra.adjoin k (Set.range ρ)).map f.toAlgHom = Algebra.adjoin k (Set.range σ)
    rw [AlgHom.map_adjoin]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨u y, (hf y).symm⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨g, rfl⟩ := u.surjective z
      exact ⟨ρ g, ⟨g, rfl⟩, hf g⟩
  let ψ : R ≃ₐ[k] S := (f.subalgebraMap R).trans (Subalgebra.equivOfEq _ _ heq)
  let l : V →ₛₗ[ψ.toRingHom] W :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun a x ↦ by
        change e (a.val x) = e (a.val (e.symm (e x)))
        rw [e.symm_apply_apply] }
  have : RingHomSurjective ψ.toRingHom := ⟨ψ.surjective⟩
  exact (l.isSemisimpleModule_iff_of_bijective e.bijective).mp hs

set_option maxHeartbeats 400000 in
/-- Faltings semisimplicity on restriction to an open subgroup of the absolute Galois group. -/
theorem isSemisimpleModule_openGaloisTate [NumberField F]
    (H : OpenSubgroup (Gal(AlgebraicClosure F / F))) :
    IsSemisimpleModule
      (Algebra.adjoin ℚ_[ℓ] (Set.range fun (γ : H) ↦
        linear A (AlgebraicClosure F) ℓ (A.map γ.val.toAlgHom)))
      (V A (AlgebraicClosure F) ℓ) := by
  let L := AlgebraicClosure F
  let E := IntermediateField.fixedField H.toSubgroup
  have hE : E.fixingSubgroup = H.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H.toSubgroup, H.isClosed⟩
  have : FiniteDimensional F E := (InfiniteGalois.isOpen_iff_finite E).mp (by
    rw [hE]
    exact H.isOpen)
  have : NumberField E := NumberField.of_module_finite F E
  let u : Gal(L/E) ≃* H.toSubgroup :=
    E.fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr hE)
  let B := ofTC (A.toTC.baseChange E)
  let e : B.Point L ≃+ A.Point L := baseChangePointEquiv A
  have hs : IsSemisimpleModule (algebra B L ℓ) (V B L ℓ) :=
    faltings_semisimplicity E L B ℓ
  refine isSemisimpleModule_of_equivariant_equiv
    (fun (γ : Gal(L/E)) ↦ linear B L ℓ (B.map γ.toAlgHom)) _ u.toEquiv
    (rationalTatePointEquiv ℓ e) ?_ hs
  intro γ x
  exact rationalTatePointEquiv_intertwines A ℓ B e _ _ (baseChangePointEquiv_map A γ.toAlgHom) x

/-- The rational Tate action of the subgroup congruent to the identity modulo `ℓ²` is semisimple. -/
theorem isSemisimpleModule_smallTate [NumberField F] :
    IsSemisimpleModule
      (Algebra.adjoin ℚ_[ℓ] (Set.range fun (γ : smallTateSubgroup A ℓ) ↦
        linear A (AlgebraicClosure F) ℓ (A.map γ.val.toAlgHom)))
      (V A (AlgebraicClosure F) ℓ) :=
  isSemisimpleModule_openGaloisTate A ℓ (smallTateSubgroup A ℓ)

private def linearRingHom {E L : Type} [Field E] [Field L] [Algebra E L]
    (B : SAV.AbVar E) :
    AddMonoid.End (B.Point L) →+* Module.End ℚ_[ℓ] (V B L ℓ) :=
  let T := TateModule ℓ (B.Point L)
  let a : AddMonoid.End (B.Point L) →+* Module.End ℤ_[ℓ] T :=
    { toFun := TateModule.mapLinearMap
      map_one' := by ext x n; rfl
      map_mul' := by intro f g; ext x n; rfl
      map_zero' := by ext x n; rfl
      map_add' := by intro f g; ext x n; rfl }
  (Module.End.baseChangeHom ℤ_[ℓ] ℚ_[ℓ] _).toRingHom.comp a

private theorem represented_commutes_tate {E L : Type} [Field E] [Field L] [Algebra E L]
    (B : SAV.AbVar E) (f : LogBound.Projection.ring B L) (σ : Gal(L/E)) :
    linear B L ℓ (B.map σ.toAlgHom) * linear B L ℓ f.val =
      linear B L ℓ f.val * linear B L ℓ (B.map σ.toAlgHom) := by
  let t : AddMonoid.End (B.Point L) := B.map σ.toAlgHom
  have ht : t * f.val = f.val * t := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨g, hg⟩ := f.property
    apply Additive.toMul.injective
    change specMap σ.toAlgHom ≫ Additive.toMul (f.val x) =
      Additive.toMul (f.val (B.map σ.toAlgHom x))
    refine (congrArg (fun z : spec E L ⟶ B.sch ↦ specMap σ.toAlgHom ≫ z) (hg x)).trans ?_
    exact (Category.assoc _ _ _).symm.trans (hg (B.map σ.toAlgHom x)).symm
  let j := linearRingHom ℓ (L := L) B
  exact (j.map_mul t f.val).symm.trans ((congrArg j ht).trans (j.map_mul f.val t))

set_option maxHeartbeats 400000 in
/-- The commutant of an open Galois subgroup on rational Tate space is spanned by
commuting endomorphisms integral over the integers. -/
theorem mem_span_integral_commutant_openGaloisTate [NumberField F]
    (H : OpenSubgroup (Gal(AlgebraicClosure F / F)))
    (X : Module.End ℚ_[ℓ] (V A (AlgebraicClosure F) ℓ))
    (hX : ∀ (γ : H), linear A (AlgebraicClosure F) ℓ (A.map γ.val.toAlgHom) * X =
      X * linear A (AlgebraicClosure F) ℓ (A.map γ.val.toAlgHom)) :
    X ∈ Submodule.span ℚ_[ℓ] {R : Module.End ℚ_[ℓ] (V A (AlgebraicClosure F) ℓ) |
      IsIntegral ℤ R ∧ ∀ (γ : H), linear A (AlgebraicClosure F) ℓ (A.map γ.val.toAlgHom) * R =
        R * linear A (AlgebraicClosure F) ℓ (A.map γ.val.toAlgHom)} := by
  let L := AlgebraicClosure F
  let E := IntermediateField.fixedField H.toSubgroup
  have hE : E.fixingSubgroup = H.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H.toSubgroup, H.isClosed⟩
  have : FiniteDimensional F E := (InfiniteGalois.isOpen_iff_finite E).mp (by
    rw [hE]
    exact H.isOpen)
  have : NumberField E := NumberField.of_module_finite F E
  let u : Gal(L/E) ≃* H.toSubgroup :=
    E.fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr hE)
  let B := ofTC (A.toTC.baseChange E)
  let e : B.Point L ≃+ A.Point L := baseChangePointEquiv A
  let eT := rationalTatePointEquiv ℓ e
  let q := eT.conjAlgEquiv ℚ_[ℓ]
  let ρB (σ : Gal(L/E)) := linear B L ℓ (B.map σ.toAlgHom)
  let ρA (γ : H) := linear A L ℓ (A.map γ.val.toAlgHom)
  have hq (σ : Gal(L/E)) : q (ρB σ) = ρA (u σ) := by
    apply LinearMap.ext
    intro x
    change eT (ρB σ (eT.symm x)) = ρA (u σ) x
    have hc := rationalTatePointEquiv_intertwines A ℓ B e _ _
      (baseChangePointEquiv_map A σ.toAlgHom) (eT.symm x)
    exact hc.trans (congrArg (ρA (u σ)) (eT.apply_symm_apply x))
  let Y := q.symm X
  have hY (σ : Gal(L/E)) : ρB σ * Y = Y * ρB σ := by
    apply q.injective
    rw [map_mul, map_mul, hq, show q Y = X from q.apply_symm_apply X]
    exact hX (u σ)
  have hs := faltings_commutant E L B ℓ Y hY
  let S := {R : Module.End ℚ_[ℓ] (V A L ℓ) | IsIntegral ℤ R ∧ ∀ γ, ρA γ * R = R * ρA γ}
  suffices q Y ∈ Submodule.span ℚ_[ℓ] S by
    rwa [show q Y = X from q.apply_symm_apply X] at this
  apply (Submodule.span_le.mpr ?_ : _ ≤ (Submodule.span ℚ_[ℓ] S).comap q.toLinearMap) hs
  rintro _ ⟨f, hf, rfl⟩
  apply Submodule.subset_span
  have : Module.Finite ℤ (LogBound.Projection.ring B L) :=
    (integralEndomorphisms E L B).1
  let j : LogBound.Projection.ring B L →+* Module.End ℚ_[ℓ] (V A L ℓ) :=
    q.toRingHom.comp ((linearRingHom ℓ B).comp (LogBound.Projection.ring B L).subtype)
  let f' : LogBound.Projection.ring B L := ⟨f, hf⟩
  refine ⟨?_, ?_⟩
  · have h : IsIntegral ℤ (j f') := IsIntegral.map_of_comp_eq (RingHom.id ℤ) j
      (by ext n; simp) (IsIntegral.of_finite ℤ f')
    exact h
  · intro γ
    obtain ⟨σ, rfl⟩ := u.surjective γ
    rw [← hq]
    change q (ρB σ) * q (linear B L ℓ f) = q (linear B L ℓ f) * q (ρB σ)
    rw [← map_mul, ← map_mul]
    exact congrArg q (represented_commutes_tate ℓ B ⟨f, hf⟩ σ)

/-- Integral endomorphisms have integral eigenvalues after extension of the coefficient field. -/
theorem isIntegral_of_isRoot_charpoly_map {k K M : Type*} [Field k] [Field K]
    [Algebra k K] [AddCommGroup M] [Module k M] [Module.Finite k M]
    (f : Module.End k M) (hf : IsIntegral ℤ f) {x : K}
    (hx : (f.charpoly.map (algebraMap k K)).IsRoot x) :
    IsIntegral ℤ x := by
  let f' : Module.End K (K ⊗[k] M) := f.baseChange K
  have hf' : IsIntegral ℤ f' := hf.map (Module.End.baseChangeHom k K M)
  have he : f'.HasEigenvalue x := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly f' x).mpr
    simpa only [f', LinearMap.charpoly_baseChange] using hx
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  obtain ⟨P, hm, hp⟩ := hf'
  have hp' : Polynomial.aeval f' (P.map (algebraMap ℤ K)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, hp]
  have h := Module.End.aeval_apply_of_hasEigenvector (p := P.map (algebraMap ℤ K)) hv
  rw [hp', LinearMap.zero_apply] at h
  refine ⟨P, hm, ?_⟩
  rw [← Polynomial.eval_map]
  exact (smul_eq_zero.mp h.symm).resolve_right hv.2

/-- In characteristic zero, the eigenvalues of an integral endomorphism are algebraic
over the rational numbers after extension of the coefficient field. -/
theorem isAlgebraic_of_isRoot_charpoly_map {k K M : Type*} [Field k] [Field K] [CharZero K]
    [Algebra k K] [AddCommGroup M] [Module k M] [Module.Finite k M]
    (f : Module.End k M) (hf : IsIntegral ℤ f) {x : K}
    (hx : (f.charpoly.map (algebraMap k K)).IsRoot x) :
    IsAlgebraic ℚ x :=
  ((isIntegral_of_isRoot_charpoly_map f hf hx).tower_top (A := ℚ)).isAlgebraic

end

end SectionConjecture.Standard
