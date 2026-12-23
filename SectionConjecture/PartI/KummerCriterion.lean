import SectionConjecture.PartI.PointPicard
import SectionConjecture.PartI.CentreModel
import SectionConjecture.PartI.TowerCart
import SectionConjecture.PartI.TensorCentreReduction

/-!
# The Kummer character of a divisible principal divisor

After extending the constants again in the Abel test of Lemma 9.3
(`lem:fibre`), the curve has two distinguished places,
the diagonal and a point defined over the old algebraically closed constants.
Identify their Abel values by specialization on a smooth proper model. Weil
reciprocity shows that fixing a division point of their difference kills the
Kummer character of every divisible principal divisor.
-/

namespace SectionConjecture.ConstantExtension

open AlgebraicGeometry CategoryTheory SAV AbelKummer
open scoped TensorProduct

variable {K E k₀ k B L : Type} [Field K] [Field E] [CharZero E]
  [Field k₀] [IsAlgClosed k₀] [Field k] [IsAlgClosed k] [Algebra K k₀] [Algebra K k]
  [Algebra k₀ k] [IsScalarTower K k₀ k] [Algebra K E] [Algebra E k] [IsScalarTower K E k]
  [Field B] [Algebra k₀ B] [Field L] [Algebra k L] [Algebra (k ⊗[k₀] B) L]
  [IsScalarTower k (k ⊗[k₀] B) L] [IsFractionRing (k ⊗[k₀] B) L]

omit [IsAlgClosed k₀] in
/-- On the geometric curve the Abel morphism is realized on the centres of
places, with degree-zero classes identified with all the points of the
abelian variety. -/
theorem exists_tensor_abel_classes (X : SmoothProjCurve K) (η : spec K E ⟶ X.toOver)
    (ξ : spec k₀ B ⟶ (X.baseChangeModel k₀).toOver) (hf : Flat ξ.left) (hm : Mono ξ.left)
    (hL : TauCeti.IsFunctionField k L) (P : TauCeti.Place k L)
    (hP : X.forgetCentre (tensorCentre ξ hL P) = specMap (IsScalarTower.toAlgHom K E k) ≫ η) :
    ∃ (A : SAV.AbVar E) (ψ : X.baseChange E ⟶ A.sch),
      let α := fun R ↦ relativeAbelValue A ψ (X.forgetCentre (tensorCentre ξ hL R))
      (∀ D : TauCeti.Divisor k L, TauCeti.Divisor.degree D = 0 → abelSum α D = 0 →
        ∃ f : Lˣ, TauCeti.Divisor.principal hL f = D) ∧
      ∀ a : A.Point k, ∃ D : TauCeti.Divisor k L,
        TauCeti.Divisor.degree D = 0 ∧ abelSum α D = a := by
  let X₀ := X.baseChangeModel k₀
  let Y := X₀.baseChangeModel k
  have : IsIntegral Y.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton Y.toOver.hom
  have : AlgebraicGeometry.IsNoetherian Y.toOver.left := Y.toOver.hom.noetherian_dom
  let reg (z : Y.toOver.left) : IsRegularLocalRing (Y.toOver.left.Os z) :=
    (Y.toOver.hom.smoothAt z).isRegularLocalRing
  have hd : Order.krullDim Y.toOver.left ≤ 1 := by
    rw [← Scheme.topologicalKrullDim_eq]
    exact Y.dim_eq_one.le
  obtain ⟨e, t, he, ht, hc⟩ := exists_centre_model hL X₀ ξ hf hm
  obtain ⟨c, hcart⟩ := X.exists_towerCart (E := E) (k0 := k₀) (k := k)
  refine X.exists_geometric_abel_classes η hL c reg hd e t he ht
    (fun R ↦ X.forgetCentre (tensorCentre ξ hL R)) ?_ P hP
  intro R
  rw [hcart]
  exact hc R

variable [CharZero k₀] [CharZero k]

set_option maxHeartbeats 400000 in
/-- The diagonal residue of a function with divisor divisible by `n` has all
its `n`th roots fixed by every automorphism fixing a division point of the
Abel difference of the generic and constant points. -/
theorem fixes_root_of_tensor_division (X : SmoothProjCurve K) (η : spec K E ⟶ X.toOver)
    (ξ : spec k₀ B ⟶ (X.baseChangeModel k₀).toOver) (hf : Flat ξ.left) (hm : Mono ξ.left)
    (hB : IsCurveFunctionField k₀ B) (j : B →ₐ[k₀] k)
    (hj : X.forgetCentre (specMap j ≫ ξ) = specMap (IsScalarTower.toAlgHom K E k) ≫ η)
    (q : spec k₀ k₀ ⟶ (X.baseChangeModel k₀).toOver)
    {n : ℕ} (hn : 0 < n) (σ : k ≃ₐ[k₀] k) (hσ : ∀ b, σ (j b) = j b)
    (hfix : ∀ (A : SAV.AbVar E) (ψ : X.baseChange E ⟶ A.sch),
      ∃ (f : Gal(k/E)) (b : A.Point k), (∀ x, f x = σ x) ∧
        n • b = relativeAbelValue A ψ (specMap (IsScalarTower.toAlgHom K E k) ≫ η) -
          relativeAbelValue A ψ (X.forgetCentre (specMap (Algebra.ofId k₀ k) ≫ q)) ∧
        A.map f.toAlgHom b = b)
    {c : Bˣ} (hc : ∀ R : TauCeti.Place k₀ B, (n : ℤ) ∣ R.ord (c : B))
    (z : k) (hz : z ^ n = j c) : σ z = z := by
  have : IsDomain (k ⊗[k₀] B) := tensor_domain k hB
  let L := FractionRing (k ⊗[k₀] B)
  have hL : TauCeti.IsFunctionField k L := (curve (k := k) hB L).isFunctionField.exists_finite
  obtain ⟨P, hP⟩ := exists_isDiagonal (L := L) hB j
  obtain ⟨Q, ⟨x, hx⟩, hQ, hq⟩ := exists_tensorCentre_constant _ ξ hL hf hm q
  have hp : X.forgetCentre (tensorCentre ξ hL P) =
      specMap (IsScalarTower.toAlgHom K E k) ≫ η := by
    rw [tensorCentre_diagonal ξ hL j P hP, hj]
  obtain ⟨A, ψ, hker, hsurj⟩ := exists_tensor_abel_classes X η ξ hf hm hL P hp
  obtain ⟨f, b, he, hb, hfb⟩ := hfix A ψ
  let α (R : TauCeti.Place k L) := relativeAbelValue A ψ (X.forgetCentre (tensorCentre ξ hL R))
  have hb' : n • b = α P - α Q := by unfold α; rw [hp, hq, hb]
  let i : B →ₐ[k₀] L := (IsScalarTower.toAlgHom k₀ (k ⊗[k₀] B) L).comp
    Algebra.TensorProduct.includeRight
  have hα (R : TauCeti.Place k L) :
      α (TauCeti.Place.equivOfRingEquiv σ.toRingEquiv (extendConstants (E := B) (L := L) σ)
        (extendConstants_algebraMap_const σ) R) = A.map f.toAlgHom (α R) := by
    have e : f.toAlgHom.restrictScalars K = σ.toAlgHom.restrictScalars K := AlgHom.ext he
    unfold α
    rw [tensorCentre_transport, X.forgetCentre_specMap, map_relativeAbelValue, e]
  refine fixes_root_of_generic_abel_division hB.isFunctionField.exists_finite hL i j
    σ.toRingEquiv (extendConstants (E := B) (L := L) σ) (extendConstants_algebraMap_const σ)
    (extendConstants_inc σ) hσ (P := P) (Q := Q) ?_ ⟨x, hx.ne'⟩
    (hP.equivOfRingEquiv_eq σ hB hσ) (hQ σ) α hker hsurj (A.map f.toAlgHom) hα hn hb'
    hfb hc z hz
  intro b
  have h := hP ((1 : k) ⊗ₜ[k₀] b)
  rw [diagEval_tmul, one_mul] at h
  exact h

end SectionConjecture.ConstantExtension
