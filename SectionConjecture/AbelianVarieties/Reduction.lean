import OAI.NumberTheory.ShaAV.Statement.Spec
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Points of abelian varieties over valuation rings

Let `W` be a valuation ring with fraction field `K`. By the valuative criterion of
properness, every `K`-point of an abelian variety extends uniquely to a `W`-point.
Composing the inverse with a residue map gives a reduction homomorphism on points.
-/

open CategoryTheory AlgebraicGeometry

namespace SAV.AbVar

variable {F : Type} [Field F] (A : AbVar F)
  (W K : Type) [CommRing W] [IsDomain W] [ValuationRing W] [Field K] [Algebra W K]
  [IsFractionRing W K] [Algebra F W] [Algebra F K] [IsScalarTower F W K]

/-- The valuative square of a `K`-point over the base field. -/
private noncomputable def square (P : A.Point K) : ValuativeCommSq A.sch.hom where
  R := W
  K := K
  i₁ := (Additive.toMul P).left
  i₂ := Spec.map (CommRingCat.ofHom (algebraMap F W))
  commSq := ⟨by
    rw [Over.w (Additive.toMul P), ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
    rfl⟩

/-- **Valuative criterion.** Over a valuation ring, the points of an abelian variety are
the points over its fraction field. -/
theorem map_bijective_of_valuationRing :
    Function.Bijective (A.map (IsScalarTower.toAlgHom F W K)) := by
  have hu : ValuativeCriterion.Uniqueness A.sch.hom :=
    IsSeparated.valuativeCriterion _
  have he : ValuativeCriterion.Existence A.sch.hom := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) A.sch.hom := by
      rw [← UniversallyClosed.eq_valuativeCriterion]
      infer_instance
    exact h.1
  constructor
  · intro Q₁ Q₂ h
    let S := square A W K (A.map (IsScalarTower.toAlgHom F W K) Q₁)
    let l (Q : A.Point W) (hQ : A.map (IsScalarTower.toAlgHom F W K) Q =
        A.map (IsScalarTower.toAlgHom F W K) Q₁) : S.commSq.LiftStruct :=
      { l := (Additive.toMul Q).left
        fac_left := by
          change _ = (Additive.toMul (A.map (IsScalarTower.toAlgHom F W K) Q₁)).left
          rw [← hQ]
          rfl
        fac_right := Over.w (Additive.toMul Q) }
    have := hu S
    have e := congrArg CommSq.LiftStruct.l (Subsingleton.elim (l Q₁ rfl) (l Q₂ h.symm))
    apply Additive.toMul.injective
    exact Over.OverMorphism.ext e
  · intro P
    obtain ⟨⟨l⟩⟩ := he (square A W K P)
    refine ⟨Additive.ofMul (Over.homMk l.l l.fac_right), ?_⟩
    apply Additive.toMul.injective
    exact Over.OverMorphism.ext l.fac_left

/-- The points over a valuation ring and over its fraction field. -/
noncomputable def valuationEquiv : A.Point W ≃+ A.Point K :=
  AddEquiv.ofBijective _ (A.map_bijective_of_valuationRing W K)

@[simp] theorem valuationEquiv_apply (Q : A.Point W) :
    A.valuationEquiv W K Q = A.map (IsScalarTower.toAlgHom F W K) Q := rfl

end SAV.AbVar

namespace SAV.AbVar

variable {F K : Type} [Field F] [Field K] [Algebra F K] (A : AbVar F)
  (Ω : IntermediateField F K) (W : ValuationSubring K) (hΩ : ∀ z : Ω, (z : K) ∈ W)
  (ψ : W →+* Ω) (hψ : ∀ z : Ω, ψ ⟨z, hΩ z⟩ = z)

include hψ in
/-- **Reduction homomorphism.** Let `W` be a valuation ring of `K` containing a subfield
`Ω`, with a residue map `ψ : W → Ω` which is the identity on `Ω`. Extending a point to
`W` and reducing gives a homomorphism onto points over `Ω`. It is the identity on points
over `Ω` and is computed by `ψ` on points that are already defined over `W`. -/
theorem exists_reduction :
    ∃ σ : A.Point K →+ A.Point K, (∀ x, ∃ y : A.Point Ω, A.map Ω.val y = σ x) ∧
      (∀ y : A.Point Ω, σ (A.map Ω.val y) = A.map Ω.val y) ∧
      ∀ (R : Type) [CommRing R] [Algebra F R] (x : A.Point R) (q : R →ₐ[F] K)
        (hq : ∀ r, q r ∈ W), ∃ q' : R →ₐ[F] Ω, (∀ r, q' r = ψ ⟨q r, hq r⟩) ∧
          σ (A.map q x) = A.map (Ω.val.comp q') x := by
  have hF (a : F) : algebraMap F K a ∈ W := hΩ (algebraMap F Ω a)
  let : Algebra F W := ((algebraMap F K).codRestrict W.toSubring hF).toAlgebra
  have : IsScalarTower F W K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ψF : W →ₐ[F] Ω := { ψ with commutes' := fun a => hψ (algebraMap F Ω a) }
  let e := A.valuationEquiv W K
  refine ⟨(A.map (Ω.val.comp ψF)).comp e.symm.toAddMonoidHom,
    fun x => ⟨A.map ψF (e.symm x), ?_⟩, ?_, ?_⟩
  · change _ = A.map (Ω.val.comp ψF) _
    rw [A.map_comp]
    rfl
  · intro y
    let j : Ω →ₐ[F] W :=
      { toFun := fun z => ⟨z, hΩ z⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    have he : e (A.map j y) = A.map Ω.val y := by
      rw [valuationEquiv_apply, ← A.map_comp]
      rfl
    change A.map (Ω.val.comp ψF) (e.symm (A.map Ω.val y)) = _
    have hj : (Ω.val.comp ψF).comp j = Ω.val :=
      AlgHom.ext fun z => congrArg Subtype.val (hψ z)
    rw [← he, AddEquiv.symm_apply_apply, ← A.map_comp, hj, he]
  · intro R _ _ x q hq
    let q₀ : R →ₐ[F] W :=
      { toFun := fun r => ⟨q r, hq r⟩
        map_one' := Subtype.ext q.map_one
        map_mul' := fun a b => Subtype.ext (q.map_mul a b)
        map_zero' := Subtype.ext q.map_zero
        map_add' := fun a b => Subtype.ext (q.map_add a b)
        commutes' := fun a => Subtype.ext (q.commutes a) }
    refine ⟨ψF.comp q₀, fun r => rfl, ?_⟩
    have he : e (A.map q₀ x) = A.map q x := by
      rw [valuationEquiv_apply, ← A.map_comp]
      rfl
    change A.map (Ω.val.comp ψF) (e.symm (A.map q x)) = _
    rw [← he, AddEquiv.symm_apply_apply, ← A.map_comp]
    rfl

end SAV.AbVar
