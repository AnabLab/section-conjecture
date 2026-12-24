import SectionConjecture.Standard.AlbaneseBridge
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsogenyProof
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic

/-!
# Images of homomorphisms and factors of idempotents

Item A5a of the Theorem 5.1 work list (#557, #582). A homomorphism `φ : A → B` of abelian
varieties factors as a surjection onto an abelian variety followed by a closed immersion
(openai/math's `IsogenyTheory.image`, transported to TauCeti's `AbelianVariety`). For `e ∈ End A`
with `e² = N e` this gives the factor `eA` with `a : A → eA` and `i : eA → A` such that
`i ∘ a = e` and `a ∘ i = [N]`.
-/

namespace SectionConjecture

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.AGp
open OAI.AlgebraicGeometry.FunctionFieldBSD
open TauCeti.AlgebraicGeometry
open LogBound.Vertical (model model_abVar)
open JacobianExistence (asTC model_group exists_agpHom)

noncomputable section

variable {K : Type} [Field K]

private theorem exists_hom_to {A : AbelianVariety K} {C : AGp (Sp K)} (hC : C.AbVar)
    (q : model (ofTC A) ⟶ C) :
    ∃ Q : A ⟶ asTC hC, AbelianVariety.Hom.toOverHom Q = q.asOver := by
  have h : @IsMonHom _ _ _ A.toOver C.over (model (ofTC A)).overGrp.toMonObj
      C.overGrp.toMonObj q.asOver :=
    inferInstanceAs (IsMonHom q.asOver)
  rw [model_group A] at h
  let f : A.toOver ⟶ (asTC hC).toOver := q.asOver
  have hf : IsMonHom f := h
  exact ⟨AbelianVariety.Hom.mk' f (IsMonHom.one_hom f) (IsMonHom.mul_hom f),
    AbelianVariety.Hom.toOverHom_mk' f _ _⟩

private theorem exists_hom_from {B : AbelianVariety K} {C : AGp (Sp K)} (hC : C.AbVar)
    (i : C ⟶ model (ofTC B)) :
    ∃ I : asTC hC ⟶ B, AbelianVariety.Hom.toOverHom I = i.asOver := by
  have h : @IsMonHom _ _ _ C.over B.toOver C.overGrp.toMonObj
      (model (ofTC B)).overGrp.toMonObj i.asOver :=
    inferInstanceAs (IsMonHom i.asOver)
  rw [model_group B] at h
  let f : (asTC hC).toOver ⟶ B.toOver := i.asOver
  have hf : IsMonHom f := h
  exact ⟨AbelianVariety.Hom.mk' f (IsMonHom.one_hom f) (IsMonHom.mul_hom f),
    AbelianVariety.Hom.toOverHom_mk' f _ _⟩

/-- **The image of a homomorphism of abelian varieties.** Every `φ : A → B` factors as a
surjection `a` onto an abelian variety `C` followed by a closed immersion `i`. -/
theorem AbelianVariety.exists_image_factorization {A B : AbelianVariety K} (φ : A ⟶ B) :
    ∃ (C : AbelianVariety K) (a : A ⟶ C) (i : C ⟶ B), a ≫ i = φ ∧
      Surjective (AbelianVariety.Hom.toOverHom a).left ∧
      IsClosedImmersion (AbelianVariety.Hom.toOverHom i).left := by
  obtain ⟨ψ, hψ⟩ := exists_agpHom φ
  obtain ⟨C, q, i, hqi, hC, hq, -, hi⟩ := IsogenyTheory.image (model_abVar (ofTC A)) ψ
  obtain ⟨Q, hQ⟩ := exists_hom_to hC q
  obtain ⟨I, hI⟩ := exists_hom_from hC i
  refine ⟨asTC hC, Q, I, ?_, ?_, ?_⟩
  · apply AbelianVariety.Hom.toOverHom_injective
    rw [AbelianVariety.Hom.toOverHom_comp, hQ, hI, ← hψ, ← hqi, asOver_comp]
    rfl
  · rw [hQ]
    exact hq
  · rw [hI]
    exact hi

/-- **`a ∘ i = [N]` for a factorization of `e` with `e² = N e`**: if `a : A → B` is surjective,
`i : B → A` is a closed immersion and `a ≫ i = e`, then `i ≫ a = [N]`. Indeed
`a ≫ (i ≫ a) ≫ i = e² = N e = a ≫ [N] ≫ i`, and `a` is an epimorphism and `i` a monomorphism. -/
theorem AbelianVariety.comp_eq_mulBy_of_mul_self {A B : AbelianVariety K} {a : A ⟶ B}
    {i : B ⟶ A} {e : AbelianVariety.End A} {N : ℕ} (hai : a ≫ i = AbelianVariety.End.toHom e)
    (he : e * e = N • e) (ha : Surjective (AbelianVariety.Hom.toOverHom a).left)
    (hi : IsClosedImmersion (AbelianVariety.Hom.toOverHom i).left) :
    i ≫ a = AbelianVariety.mulBy B N := by
  have hsq : a ≫ (i ≫ a) ≫ i = a ≫ AbelianVariety.mulBy B N ≫ i := by
    rw [AbelianVariety.mulBy_comp]
    calc a ≫ (i ≫ a) ≫ i = (a ≫ i) ≫ (a ≫ i) := by simp only [Category.assoc]
      _ = (a ≫ i) ≫ AbelianVariety.mulBy A N := by
        rw [hai, AbelianVariety.mulBy, ← AbelianVariety.End.toHom_mul,
          ← AbelianVariety.End.toHom_mul, Int.cast_natCast, ← nsmul_eq_mul, he]
      _ = a ≫ i ≫ AbelianVariety.mulBy A N := Category.assoc _ _ _
  have hi' : (i ≫ a) ≫ i = AbelianVariety.mulBy B N ≫ i := by
    have : Surjective (AbelianVariety.Hom.toSchemeHom a) := ha
    apply AbelianVariety.Hom.ext
    have h := congrArg AbelianVariety.Hom.toSchemeHom hsq
    simp only [AbelianVariety.Hom.toSchemeHom_comp] at h ⊢
    refine ext_of_isDominant_of_isSeparated A.toOver.hom ?_
      (AbelianVariety.Hom.toSchemeHom a) ?_
    · simp only [Category.assoc, AbelianVariety.Hom.toSchemeHom_comp_hom]
    · simpa only [Category.assoc] using h
  apply AbelianVariety.Hom.ext
  have := congrArg AbelianVariety.Hom.toSchemeHom hi'
  simp only [AbelianVariety.Hom.toSchemeHom_comp] at this
  exact (cancel_mono _).mp this

/-- **The factor of `A` cut out by `e`**, for `e ∈ End A` with `e² = N e`: an abelian variety `B`
with `a : A → B` surjective and `i : B → A` a closed immersion, such that `i ∘ a = e` and
`a ∘ i = [N]`. Multiplication in `End A` is composition in `Function.comp` order. -/
theorem AbelianVariety.exists_factor_of_mul_self {A : AbelianVariety K} (e : AbelianVariety.End A)
    (N : ℕ) (he : e * e = N • e) :
    ∃ (B : AbelianVariety K) (a : A ⟶ B) (i : B ⟶ A),
      a ≫ i = AbelianVariety.End.toHom e ∧ i ≫ a = AbelianVariety.mulBy B N ∧
      Surjective (AbelianVariety.Hom.toOverHom a).left ∧
      IsClosedImmersion (AbelianVariety.Hom.toOverHom i).left := by
  obtain ⟨B, a, i, hai, ha, hi⟩ := exists_image_factorization (AbelianVariety.End.toHom e)
  exact ⟨B, a, i, hai, AbelianVariety.comp_eq_mulBy_of_mul_self hai he ha hi, ha, hi⟩

end

end SectionConjecture
