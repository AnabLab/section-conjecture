import SectionConjecture.Standard.AbelJacobiTheorem
import SectionConjecture.Standard.AbelJacobiSystem
import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.Standard.InvariantDivisorDescent

/-!
# Rational points of a Jacobian are classes of Galois-invariant divisors

Input of `JacobianData.exists_galoisInvariant_divisor` (`Standard/JacobianTraces.lean`). For a
curve `C` over a perfect field `k` with a point `o ∈ C(k)`, every `P ∈ J(k)` is, in `J(k̄)`, the
Abel–Jacobi sum of a `Gal(k̄/k)`-invariant divisor of degree zero on `C_k̄`.

* `SmoothProjCurve.exists_invariant_add_principal` (standard): on `C_k̄`, a divisor whose class is
  `Gal(k̄/k)`-invariant is linearly equivalent to an invariant divisor, as `C(k) ≠ ∅`;
* `SmoothProjCurve.AbelJacobiSystem.abelValue_basePoint`: for a coherent system, the Abel–Jacobi
  map over `k̄` at the image `ō` of `o` is the base change of the one over `k` at `o`;
* `SmoothProjCurve.AbelJacobiSystem.exists_galoisInvariant_divisor`: the result for a coherent
  system. Jacobi inversion over `k̄` (`JacobianData.abel_jacobi`) writes `P` as the sum of a
  degree-zero divisor `D₀`; as `P` is rational, `σ D₀ - D₀` has sum zero, so it is principal, and
  `D₀` can be replaced by an invariant divisor.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry AbelKummer ConstantExtension
open scoped TensorProduct CategoryTheory.MonObj

variable {K : Type} [Field K]

/-- `A_K ≅ A`, for an abelian variety `A` over `K`, with the group structure of `A_K` on the
source. -/
def abelianVarietySelfIso (A : AbelianVariety K) : (A.baseChange K).toOver ≅ A.toOver :=
  baseChangeSelfIso A.toOver

/-- `A_K ≅ A` is a homomorphism: it preserves the identity (rigidity). -/
theorem isMonHom_abelianVarietySelfIso (A : AbelianVariety K) :
    IsMonHom (abelianVarietySelfIso A).hom := by
  apply isMonHom_of_one_hom
  apply Over.OverMorphism.ext
  change η[(A.baseChange K).toOver].left ≫ SmoothProjCurve.baseChangeFst A K = η[A.toOver].left
  rw [unit_left_fst, spec_algebraMap_self, Category.id_comp]

namespace SmoothProjCurve

/-- **Standard result.** Let `X` be a smooth projective geometrically integral curve over a
perfect field `K` with a `K`-rational point, `ξ : Spec E → X` its generic point (a flat
monomorphism, so `E = K(X)`), `K̄` an algebraic closure and `L = Frac(K̄ ⊗_K E) = K̄(X)` the
function field of `X_{K̄}`, with `σ ∈ Gal(K̄/K)` acting as `σ ⊗ 1` (`extendConstants`). If the
class of a divisor `D` on `L` is `Gal(K̄/K)`-invariant, that is, `σ D - D` is principal for every
`σ`, then `D` is linearly equivalent to a `Gal(K̄/K)`-invariant divisor `D + div f`.

This is the surjectivity of `Pic(X) → Pic(X_{K̄})^{Gal(K̄/K)}` for `X(K) ≠ ∅`. By J. S. Milne,
*Abelian Varieties* (course notes, v2.00, 2008), Chapter III, Theorem 1.6 and the remark after
it (= Milne, *Jacobian Varieties*, in *Arithmetic Geometry*, Springer, 1986, Theorem 1.1), the
map `ι : Pic⁰(X_{K'}) → J(K')` is an isomorphism, natural in `K'`, for every field `K' ⊇ K` with
`X(K') ≠ ∅`; so `Pic⁰(X) = J(K) = J(K̄)^G = Pic⁰(X_{K̄})^G`. Subtracting a multiple of the
rational point reduces to degree zero, and the pullback of a `K`-rational divisor is invariant
(J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer, 2009, §II.3).
Directly: write `σ D - D = div g_σ`; at the place `R₀` over the rational point, which is fixed,
`ord_{R₀} g_σ = 0`, so normalize `g_σ(R₀) = 1`. Then `σ ↦ g_σ` is a cocycle, factoring through
a finite quotient `Gal(K''/K)` with values in `K''(X)ˣ`, and Hilbert's Theorem 90 for the Galois
extension `K''(X)/K(X)` (J.-P. Serre, *Local Fields*, Springer GTM 67, 1979, Chapter X, §1,
Proposition 2) gives `g_σ = σ(h)/h`; take `f = h⁻¹`.

Search: not in Mathlib, TauCeti or openai/math (searched `Pic`, `invariant`, `Hilbert90`,
`transport`, `principal`). `Standard/ArtinSchreierPRank.lean` has the analogue for a cyclic
cover of the projective line (`exists_div_eq_of_invariant`).
Proof: from `exists_transport_add_principal_eq` (the normalized cocycle and Hilbert 90), at the
fixed place of `exists_tensorCentre_constant`, with `exists_finiteDimensional_transport_eq`. -/
theorem exists_invariant_add_principal [PerfectField K] {E Kb L : Type} [Field E] [Algebra K E]
    [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb] [Field L] [Algebra Kb L]
    [Algebra (Kb ⊗[K] E) L] [IsScalarTower Kb (Kb ⊗[K] E) L] [IsFractionRing (Kb ⊗[K] E) L]
    (X : SmoothProjCurve K) (ξ : SAV.spec K E ⟶ X.toOver) (hflat : Flat ξ.left)
    (hmono : Mono ξ.left) (hL : TauCeti.IsFunctionField Kb L) (hX : Nonempty (X.Point K))
    (D : TauCeti.Divisor Kb L)
    (hD : ∀ σ : Kb ≃ₐ[K] Kb, ∃ g : Lˣ, TauCeti.Divisor.principal hL g =
      transport σ.toRingEquiv (extendConstants (E := E) (L := L) σ)
        (extendConstants_algebraMap_const σ) D - D) :
    ∃ f : Lˣ, ∀ σ : Kb ≃ₐ[K] Kb,
      transport σ.toRingEquiv (extendConstants (E := E) (L := L) σ)
          (extendConstants_algebraMap_const σ) (D + TauCeti.Divisor.principal hL f) =
        D + TauCeti.Divisor.principal hL f := by
  have := IsAlgClosure.isAlgClosed (R := K) (K := Kb)
  have : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic
  obtain ⟨o⟩ := hX
  obtain ⟨R₀, -, hR₀, -⟩ := exists_tensorCentre_constant X ξ hL hflat hmono
    (toUnit (SAV.spec K K) ≫ o ≫ (baseChangeSelfIso X.toOver).hom)
  obtain ⟨F, hF, hFD⟩ := exists_finiteDimensional_transport_eq X ξ hflat hmono hL D
  exact exists_transport_add_principal_eq hL hR₀ F hFD hD

namespace AbelJacobiSystem

variable {X : SmoothProjCurve K}

/-- For a coherent system, the Abel–Jacobi value along the identity of `Ω`, based at the image
`ō` of `o ∈ X(K)`, is the value at the point `w` of the morphism `X → J` given by the Abel–Jacobi
map over `K` based at `o` (`abelJacobi_baseChange`). -/
theorem abelValue_basePoint (𝒮 : X.AbelJacobiSystem) (o : X.Point K) (Ω : Type) [Field Ω]
    [Algebra K Ω] (w : SAV.spec K Ω ⟶ X.toOver) :
    abelValue (ofTC 𝒮.J) (𝒮.abelJacobi Ω (X.rationalPointOfSpec
        (toUnit (SAV.spec K Ω) ≫ o ≫ (baseChangeSelfIso X.toOver).hom))) (AlgHom.id K Ω) w =
      Additive.ofMul (w ≫ (baseChangeSelfIso X.toOver).inv ≫ 𝒮.abelJacobi K o ≫
        (baseChangeSelfIso 𝒮.J.toOver).hom) := by
  set q := toUnit (SAV.spec K Ω) ≫ o ≫ (baseChangeSelfIso X.toOver).hom
  have hq : (X.rationalPointOfSpec q).left ≫
      SmoothProjCurve.baseChangeProj X.toOver (Algebra.ofId K Ω) =
        Spec.map (CommRingCat.ofHom (Algebra.ofId K Ω).toRingHom) ≫ o.left := by
    apply bc_ext (L := K)
    · rw [Category.assoc, baseChangeProj_bcFst, rationalPointOfSpec_left]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, baseChangeProj_hom, Over.w_assoc, Category.assoc, Over.w o]
      rfl
  have hw : baseChangePoint (AlgHom.id K Ω) w ≫
      SmoothProjCurve.baseChangeProj X.toOver (Algebra.ofId K Ω) =
        w.left ≫ (baseChangeSelfIso X.toOver).inv.left := by
    have hi : (baseChangeSelfIso X.toOver).inv.left ≫ bcFst K X.toOver = 𝟙 _ :=
      congrArg CommaMorphism.left (baseChangeSelfIso X.toOver).inv_hom_id
    apply bc_ext (L := K)
    · rw [Category.assoc, baseChangeProj_bcFst, Category.assoc, hi, Category.comp_id]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, baseChangeProj_hom, Category.assoc, Over.w]
      change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ _ = _
      rw [pullback.lift_snd_assoc, SAV.specMap_id, Over.id_left]
      exact (Category.id_comp _).trans (Over.w w).symm
  have h := 𝒮.abelJacobi_baseChange K Ω (Algebra.ofId K Ω) o _ hq
  apply congrArg Additive.ofMul
  ext1
  change baseChangePoint (AlgHom.id K Ω) w ≫ ((𝒮.abelJacobi Ω (X.rationalPointOfSpec q)).left ≫
    SmoothProjCurve.baseChangeFst 𝒮.J Ω) = _
  rw [← h, ← Category.assoc, hw]
  rfl

/-- **Rational points of a Jacobian are classes of invariant divisors**, for a coherent system
`𝒮` of Abel–Jacobi maps of a curve `X` over a perfect field `K` with a point `o ∈ X(K)`: every
`P ∈ J(K)` is, in `J(K̄)`, the sum `∑ n_y a_o(y)` over a `Gal(K̄/K)`-invariant divisor
`∑ n_y y` of degree zero on `X_{K̄}`. Jacobi inversion over `K̄` (`JacobianData.abel_jacobi`,
based at the image of `o`) gives a degree-zero divisor `D₀` with sum `P`. For `σ ∈ Gal(K̄/K)`,
`σ D₀ - D₀` has degree zero and sum `σ P - P = 0`, so it is principal (Abel), and
`exists_invariant_add_principal` replaces `D₀` by an invariant divisor with the same sum. -/
theorem exists_galoisInvariant_divisor [PerfectField K] (𝒮 : X.AbelJacobiSystem)
    (o : X.Point K) (P : (ofTC 𝒮.J).Point K) :
    ∃ D : (SAV.spec K (AlgebraicClosure K) ⟶ X.toOver) →₀ ℤ,
      (∀ (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) y,
        D (SAV.specMap (g : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) ≫ y) = D y) ∧
      (D.sum fun _ n ↦ n) = 0 ∧
      (ofTC 𝒮.J).map (Algebra.ofId K (AlgebraicClosure K)) P =
        D.sum fun y n ↦ n • show (ofTC 𝒮.J).Point (AlgebraicClosure K) from
          Additive.ofMul (y ≫ (baseChangeSelfIso X.toOver).inv ≫ 𝒮.abelJacobi K o ≫
            (baseChangeSelfIso 𝒮.J.toOver).hom) := by
  let Kb := AlgebraicClosure K
  obtain ⟨E, _, _, ξ, hflat, hmono⟩ := X.exists_genericPoint
  have := X.isDomain_tensor ξ hflat hmono Kb
  let L := FractionRing (Kb ⊗[K] E)
  have hL : TauCeti.IsFunctionField Kb L := X.isFunctionField_tensor ξ hflat hmono Kb L
  let φ : X.toOver ⟶ (ofTC 𝒮.J).sch := (baseChangeSelfIso X.toOver).inv ≫ 𝒮.abelJacobi K o ≫
    (baseChangeSelfIso 𝒮.J.toOver).hom
  let c := tensorCentre ξ hL
  let α : TauCeti.Place Kb L → (ofTC 𝒮.J).Point Kb := fun R ↦ Additive.ofMul (c R ≫ φ)
  obtain ⟨h₁, h₂, h₃⟩ := 𝒮.toJacobianData.abel_jacobi ξ hflat hmono hL
    (X.rationalPointOfSpec (toUnit (SAV.spec K Kb) ≫ o ≫ (baseChangeSelfIso X.toOver).hom))
  have hα : (fun R ↦ abelValue (ofTC 𝒮.J) (𝒮.abelJacobi Kb (X.rationalPointOfSpec
      (toUnit (SAV.spec K Kb) ≫ o ≫ (baseChangeSelfIso X.toOver).hom))) (AlgHom.id K Kb)
      (tensorCentre ξ hL R)) = α :=
    funext fun R ↦ abelValue_basePoint 𝒮 o Kb (c R)
  simp only [hα] at h₁ h₂ h₃
  -- The Abel sums are Galois-equivariant, and `P` is Galois-invariant.
  have htr (σ : Kb ≃ₐ[K] Kb) (D : TauCeti.Divisor Kb L) :
      abelSum α (transport σ.toRingEquiv (extendConstants (E := E) (L := L) σ)
        (extendConstants_algebraMap_const σ) D) = (ofTC 𝒮.J).map σ.toAlgHom (abelSum α D) :=
    abelSum_transport _ _ _ α ((ofTC 𝒮.J).map σ.toAlgHom) (fun R ↦ by
      change Additive.ofMul (c _ ≫ φ) = Additive.ofMul (SAV.specMap σ.toAlgHom ≫ c R ≫ φ)
      exact (congrArg (fun z ↦ Additive.ofMul (z ≫ φ)) (tensorCentre_transport ξ hL σ R)).trans
        (by rw [Category.assoc])) D
  have hP (σ : Kb ≃ₐ[K] Kb) : (ofTC 𝒮.J).map σ.toAlgHom ((ofTC 𝒮.J).map (Algebra.ofId K Kb) P) =
      (ofTC 𝒮.J).map (Algebra.ofId K Kb) P := by
    rw [← SAV.AbVar.map_comp, Subsingleton.elim (σ.toAlgHom.comp (Algebra.ofId K Kb))]
  obtain ⟨D₀, hD₀, hD₀P⟩ := h₃ ((ofTC 𝒮.J).map (Algebra.ofId K Kb) P)
  obtain ⟨f, hf⟩ := X.exists_invariant_add_principal ξ hflat hmono hL ⟨o⟩ D₀ fun σ ↦
    h₂ _ (by rw [map_sub, degree_transport, hD₀, sub_zero])
      (by rw [map_sub, htr, hD₀P, hP, sub_self])
  set D := D₀ + TauCeti.Divisor.principal hL f with hDdef
  have hdeg : TauCeti.Divisor.degree D = 0 := by
    rw [map_add, hD₀, TauCeti.Divisor.degree_principal, add_zero]
  have hsum : abelSum α D = (ofTC 𝒮.J).map (Algebra.ofId K Kb) P := by
    rw [map_add, h₁, add_zero, hD₀P]
  -- Read the divisor on the points of `X(K̄)`, by the centres of the places.
  refine ⟨Finsupp.mapDomain c D, fun g y ↦ ?_, ?_, ?_⟩
  · let s : (SAV.spec K Kb ⟶ X.toOver) → (SAV.spec K Kb ⟶ X.toOver) :=
      fun z ↦ SAV.specMap (g : Kb →ₐ[K] Kb) ≫ z
    have hs : Function.Injective s := fun z z' h ↦ by
      have hg : SAV.specMap (g.symm : Kb →ₐ[K] Kb) ≫ SAV.specMap (g : Kb →ₐ[K] Kb) = 𝟙 _ := by
        rw [← SAV.specMap_comp, ← SAV.specMap_id]
        congr 1
        ext a
        exact g.symm_apply_apply a
      have h' := congrArg (SAV.specMap (g.symm : Kb →ₐ[K] Kb) ≫ ·) h
      simp only [s, ← Category.assoc, hg, Category.id_comp] at h'
      exact h'
    have key : Finsupp.mapDomain c D = Finsupp.mapDomain s (Finsupp.mapDomain c D) := by
      conv_lhs => rw [← hf g]
      rw [transport, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
        ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      congr 1
      funext R
      exact tensorCentre_transport ξ hL g R
    conv_lhs => rw [key]
    exact Finsupp.mapDomain_apply_of_injective hs _ _
  · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ← hdeg,
      TauCeti.Divisor.degree_apply]
    refine Finsupp.sum_congr fun R _ ↦ ?_
    rw [R.degree_eq_one_of_isAlgClosed_of_isFunctionField hL, Nat.cast_one, mul_one]
  · change _ = (Finsupp.mapDomain c D).sum fun y n ↦ n • Additive.ofMul (y ≫ φ)
    rw [Finsupp.sum_mapDomain_index
      (h := fun y n ↦ n • (Additive.ofMul (y ≫ φ) : (ofTC 𝒮.J).Point Kb))
      (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _), ← hsum]
    rw [abelSum, Finsupp.liftAddHom_apply]
    exact Finsupp.sum_congr fun R _ ↦ (zmultiplesHom_apply _ _ _).symm

end AbelJacobiSystem

end SmoothProjCurve

end SectionConjecture
