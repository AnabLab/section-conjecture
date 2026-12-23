import SectionConjecture.Standard.KummerEnd

/-!
# Transport of geometric endomorphisms and the Tate commutant

An embedding of an algebraic closure into an algebraically closed overfield
induces an isomorphism on Tate modules. Lift the geometric endomorphisms
along the same embedding to transport their linear span.
-/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open SectionConjecture.LogBound.Vertical (base model points points_symm base_map)

namespace SectionConjecture.Standard

/-- Factor the geometric model through a smaller field of constants. Lifting an
endomorphism along that factorization commutes with extension of its point action. -/
theorem exists_geometricEnd_liftEnd {F L K : Type} [Field F] [Field L] [Field K]
    [Algebra F L] [Algebra F K] [Algebra L K] [IsScalarTower F L K]
    (A : SAV.AbVar F) {H : AGp (Sp L)} (d : AGp.Cart (Sp.map (algebraMap F L)) H (model A))
    {G : AGp (Sp K)} (a : AGp.Cart (Sp.map (algebraMap F K)) G (model A)) :
    ∃ b : AGp.Cart (Sp.map (algebraMap L K)) G H,
      b.alg.hom ≫ d.alg.hom = a.alg.hom ∧ ∀ (f : H.End) (x : A.Point L),
        A.map (IsScalarTower.toAlgHom F L K) (geometricEnd A d f x) =
          geometricEnd A a (b.liftEnd f) (A.map (IsScalarTower.toAlgHom F L K) x) := by
  have he : Sp.map (algebraMap L K) ≫ Sp.map (algebraMap F L) = Sp.map (algebraMap F K) := by
    rw [← Sp.map_comp, ← IsScalarTower.algebraMap_eq F L K]
  obtain ⟨b, hb⟩ := a.exists_factor d he
  have hb' : b.alg.hom ≫ d.alg.hom = a.alg.hom := congrArg (fun c => c.alg.hom) hb
  let i := IsScalarTower.toAlgHom F L K
  let eL : H.ratPt ≃+ (model A).pt (base F L) :=
    d.pt (by rw [Sp.map_pt, Sp.toRingHom_pt]; rfl)
  let eK : G.ratPt ≃+ (model A).pt (base F K) :=
    a.pt (by rw [Sp.map_pt, Sp.toRingHom_pt]; rfl)
  have hpoint (y : H.ratPt) :
      geometricPointEquiv A a (b.liftRat y) = A.map i (geometricPointEquiv A d y) := by
    have h₁ : (Sp.map (algebraMap L K)).pt (Sp.pt (.id K)) = Sp.pt (algebraMap L K) := by
      rw [Sp.map_pt, Sp.toRingHom_pt]
      rfl
    have h₂ : (Sp.map (algebraMap F L)).pt (Sp.pt (algebraMap L K)) = base F K := by
      rw [Sp.map_pt, Sp.toRingHom_pt, ← IsScalarTower.algebraMap_eq F L K]
    change (points A K).symm (eK (b.liftRat y)) = A.map i ((points A L).symm (eL y))
    rw [← points_symm A i]
    apply congrArg (points A K).symm
    calc
      _ = d.pt h₂ (b.pt h₁ (b.liftRat y)) := by
        apply AGp.pt.ext
        change a.alg.hom.pt (b.liftRat y).val = d.alg.hom.pt (b.alg.hom.pt (b.liftRat y).val)
        rw [← Scheme.pt.pt_comp, hb']
      _ = _ := by
        rw [AGp.Cart.pt_liftRat, AGp.ratMap_sp]
        exact d.pt_map _ h₂ (algebraMap L K) (by simp) (base_map i) y
  refine ⟨b, hb', fun f x => ?_⟩
  obtain ⟨y, rfl⟩ := (geometricPointEquiv A d).surjective x
  rw [← hpoint y]
  change A.map i (geometricPointEquiv A d
      (f.pt _ ((geometricPointEquiv A d).symm (geometricPointEquiv A d y)))) =
    geometricPointEquiv A a ((b.liftEnd f).pt _
      ((geometricPointEquiv A a).symm (geometricPointEquiv A a (b.liftRat y))))
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, AGp.Cart.liftEnd_apply,
    AGp.Cart.liftMap_pt_liftRat, hpoint]

end SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory TauCeti
open OAI.NumberTheory.Transcendence
open scoped TensorProduct

namespace SectionConjecture.Standard
open LogBound.FixedField LogBound.Vertical

section TateConjugacy

variable {F K L : Type} [Field F] [NumberField F] [Field K] [Algebra F K] [IsAlgClosed K]
    [Field L] [Algebra F L] [IsAlgClosed L] (A : SAV.AbVar F)
    (ℓ : ℕ) [Fact ℓ.Prime]

omit [IsAlgClosed K] in
/-- Endomorphisms compatible on points are conjugate on rational Tate modules. -/
theorem tateEquiv_conj (i : L →ₐ[F] K)
    (f : AddMonoid.End (A.Point L)) (g : AddMonoid.End (A.Point K))
    (hf : ∀ x, A.map i (f x) = g (A.map i x)) :
    (tateEquivOfAlgClosed A ℓ i).conj (linear A L ℓ f) = linear A K ℓ g := by
  let e := tateEquivOfAlgClosed A ℓ i
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  change e (linear A L ℓ f (e.symm (e y))) = linear A K ℓ g (e y)
  rw [e.symm_apply_apply]
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r x =>
    change r ⊗ₜ[ℤ_[ℓ]] (TateModule.mapLinearMap (A.map i) (TateModule.mapLinearMap f x)) =
      r ⊗ₜ[ℤ_[ℓ]] (TateModule.mapLinearMap g (TateModule.mapLinearMap (A.map i) x))
    exact congrArg (fun z ↦ r ⊗ₜ[ℤ_[ℓ]] z) (TateModule.ext fun n ↦
      Subtype.ext (hf (TateModule.proj n x).val))

end TateConjugacy

variable {F K L : Type} [Field F] [NumberField F] [Field K] [Algebra F K] [IsAlgClosed K]
    [Field L] [Algebra F L] (A : SAV.AbVar F) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The commutant assertion over a chosen algebraic closure suffices after extending
scalars to any algebraically closed overfield, as in Proposition 11.1 (`eq:matrix`). -/
theorem geometric_span_of_algebraicClosure [IsAlgClosure F L]
    {G : AGp (Sp K)} (a : AGp.Cart (Sp.map (algebraMap F K)) G (model A))
    (X : Module.End ℚ_[ℓ] (V A K ℓ))
    (hX : ∀ σ : Gal(K/F), linear A K ℓ (A.map σ.toAlgHom) * X =
      X * linear A K ℓ (A.map σ.toAlgHom))
    (h : let d := (model A).cart (Sp.map (algebraMap F L))
      ∀ Y : Module.End ℚ_[ℓ] (V A L ℓ), (∀ σ : Gal(L/F), linear A L ℓ (A.map σ.toAlgHom) * Y =
        Y * linear A L ℓ (A.map σ.toAlgHom)) →
      Y ∈ Submodule.span ℚ_[ℓ] (Set.range fun f ↦ linear A L ℓ (geometricEnd A d f))) :
    X ∈ Submodule.span ℚ_[ℓ] (Set.range fun f ↦ linear A K ℓ (geometricEnd A a f)) := by
  let D := algebraicClosure F K
  let φ := IsAlgClosure.equiv F L D
  let i := D.val.comp φ.toAlgHom
  let ρ (σ : Gal(K/F)) : Gal(L/F) := φ.symm.autCongr (AlgEquiv.restrictNormalHom D σ)
  have hρ : Function.Surjective ρ := φ.symm.autCongr.surjective.comp
    (surjective_restrict_algebraicClosure (F := F) (K := K))
  have hcomp (σ : Gal(K/F)) : i.comp (ρ σ).toAlgHom = σ.toAlgHom.comp i := by
    refine AlgHom.ext fun x ↦ ?_
    change ((φ (φ.symm ((AlgEquiv.restrictNormalHom D σ) (φ x)))) : K) = σ (φ x : K)
    rw [φ.apply_symm_apply]
    exact AlgEquiv.restrictNormal_commutes σ D (φ x)
  let : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  let e := (tateEquivOfAlgClosed A ℓ i).conjAlgEquiv ℚ_[ℓ]
  let Y := e.symm X
  have he (σ : Gal(K/F)) : e (linear A L ℓ (A.map (ρ σ).toAlgHom)) =
      linear A K ℓ (A.map σ.toAlgHom) := by
    change (tateEquivOfAlgClosed A ℓ i).conj _ = _
    exact tateEquiv_conj A ℓ i (A.map (ρ σ).toAlgHom) (A.map σ.toAlgHom) fun x => by
      change A.map i (A.map (ρ σ).toAlgHom x) = A.map σ.toAlgHom (A.map i x)
      rw [← A.map_comp, ← A.map_comp, hcomp σ]
  have hY : ∀ σ : Gal(L/F), linear A L ℓ (A.map σ.toAlgHom) * Y =
      Y * linear A L ℓ (A.map σ.toAlgHom) := by
    intro σ
    obtain ⟨τ, rfl⟩ := hρ σ
    apply e.injective
    rw [map_mul, map_mul, he, show e Y = X from e.apply_symm_apply X, hX]
  let d := (model A).cart (Sp.map (algebraMap F L))
  let : Algebra L K := i.toRingHom.toAlgebra
  let : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun x ↦ (i.commutes x).symm
  obtain ⟨b, _, hb⟩ := exists_geometricEnd_liftEnd A d a
  let S := Submodule.span ℚ_[ℓ] (Set.range fun f ↦ linear A K ℓ (geometricEnd A a f))
  suffices Y ∈ S.comap e.toLinearMap by
    change e (e.symm X) ∈ S at this
    rwa [AlgEquiv.apply_symm_apply] at this
  refine Submodule.span_le.mpr ?_ (h Y hY)
  rintro _ ⟨f, rfl⟩
  exact Submodule.subset_span ⟨b.liftEnd f, (tateEquiv_conj A ℓ i _ _ (hb f)).symm⟩

end SectionConjecture.Standard
