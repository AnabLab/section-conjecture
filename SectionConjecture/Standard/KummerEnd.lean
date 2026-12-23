import SectionConjecture.Standard.TateCohomology
import SectionConjecture.Standard.BettiRealization

/-!
# Kummer comparison for geometric endomorphisms

The same Kummer embedding intertwines the action of semilinear automorphisms
and pullback by geometric endomorphisms. Use the Cartesian model to identify
its rational points with the geometric points of the original abelian variety.
-/

section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
open SectionConjecture.LogBound.Vertical (base model points points_map points_symm base_map)

namespace SectionConjecture.Standard

noncomputable section

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  (A : SAV.AbVar F) {G : AGp (Sp K)} (a : AGp.Cart (Sp.map (algebraMap F K)) G (model A))

/-- The rational points of a Cartesian model of the base change, expressed as
geometric points of the original abelian variety. -/
def geometricPointEquiv : G.ratPt ≃+ A.Point K :=
  (a.pt (by rw [Sp.map_pt, Sp.toRingHom_pt]; rfl)).trans (points A K).symm

/-- Endomorphisms of the Cartesian model act additively on the original geometric points. -/
def geometricEnd : G.End →+ AddMonoid.End (A.Point K) where
  toFun f := (geometricPointEquiv A a).toAddMonoidHom.comp
    ((f.pt (Sp.pt (.id K))).comp (geometricPointEquiv A a).symm.toAddMonoidHom)
  map_zero' := by
    ext x
    change geometricPointEquiv A a ((0 : G.End).pt _ ((geometricPointEquiv A a).symm x)) = 0
    rw [AGp.zero_pt, AddMonoidHom.zero_apply, map_zero]
  map_add' f g := by
    ext x
    let y := (geometricPointEquiv A a).symm x
    change geometricPointEquiv A a ((f + g).pt _ y) =
      geometricPointEquiv A a (f.pt _ y) + geometricPointEquiv A a (g.pt _ y)
    rw [AGp.add_pt, AddMonoidHom.add_apply, map_add]

end
end SectionConjecture.Standard
end

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Deep Module
open OAI.AlgebraicGeometry.FunctionFieldBSD FFPoly
open scoped TensorProduct

namespace SectionConjecture.Standard

open LogBound.FixedField LogBound.Vertical

private theorem comm_endMultiplication_translation {L : Type} [Field L] {G : AGp (Sp L)}
    (f : G.End) :
    (∀ n : ℕ, (n : G.End).alg.hom ≫ f.alg.hom = f.alg.hom ≫ (n : G.End).alg.hom) ∧
      ∀ x : G.ratPt, (G.ratTranslation x).hom ≫ f.alg.hom =
        f.alg.hom ≫ (G.ratTranslation (f.pt (Sp.pt (.id L)) x)).hom := by
  constructor
  · intro n
    have hc : (n : G.End) ≫ f = f ≫ (n : G.End) := by
      rw [AGp.end_natCast, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
        Category.id_comp, Category.comp_id]
    simpa only [AGp.comp_alg, SFT.comp_hom] using
      congrArg (fun z : G ⟶ G ↦ z.alg.hom) hc
  · intro x
    apply Scheme.Hom.ext_pt
    intro R _ z
    let s := G.alg.π.pt z
    let y : G.pt s := G.mkPt z rfl
    change ((G.ratTranslation x).hom ≫ f.alg.hom).pt y.val =
      (f.alg.hom ≫ (G.ratTranslation (f.pt _ x)).hom).pt y.val
    simp only [Scheme.pt.pt_comp, AGp.pt_ratTranslation, AGp.alg_val, map_add, AGp.pt_ratMap]

private theorem exists_tateEquiv_intertwines_endomorphisms
    {F L P : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup P]
    (A : SAV.AbVar F) (ℓ : ℕ) [Fact ℓ.Prime] (e : P ≃+ A.Point L) :
    ∃ E : Tate.V P ℓ ≃ₗ[ℚ_[ℓ]] V A L ℓ,
      ∀ (f : P →+ P) (d : AddMonoid.End (A.Point L)),
        (∀ x, e (f x) = d (e x)) →
          ∀ x, E (Tate.map ℓ f x) = linear A L ℓ d (E x) := by
  let f₀ := Tate.map ℓ e.toAddMonoidHom
  let g₀ := Tate.map ℓ e.symm.toAddMonoidHom
  have inv {P Q : Type} [AddCommGroup P] [AddCommGroup Q] (a : P ≃+ Q) :
      (Tate.map ℓ a.toAddMonoidHom).comp (Tate.map ℓ a.symm.toAddMonoidHom) = LinearMap.id := by
    rw [← Tate.map_comp, show a.toAddMonoidHom.comp a.symm.toAddMonoidHom = AddMonoidHom.id Q
      from AddMonoidHom.ext fun x => a.apply_symm_apply x, Tate.map_id]
  let i : Tate.V P ℓ ≃ₗ[ℚ_[ℓ]] Tate.V (A.Point L) ℓ :=
    LinearEquiv.ofLinearMap f₀ g₀ (inv e) (inv e.symm)
  let d₀ := tateModuleRatEquiv (A.Point L) ℓ
  refine ⟨i.trans d₀.symm, fun f d hd x ↦ ?_⟩
  apply d₀.injective
  change d₀ (d₀.symm (f₀ (Tate.map ℓ f x))) =
    d₀ (((TauCeti.TateModule.mapLinearMap d).baseChange ℚ_[ℓ]) (d₀.symm (f₀ x)))
  have hn := LinearMap.congr_fun (tateModuleRatEquiv_map ℓ d) (d₀.symm (f₀ x))
  rw [d₀.apply_symm_apply]
  refine Eq.trans ?_ hn.symm
  change _ = Tate.map ℓ d (d₀ (d₀.symm (f₀ x)))
  rw [d₀.apply_symm_apply]
  exact Tate.map_comm ℓ hd x

attribute [local implicit_reducible] SFT.forget in
set_option maxHeartbeats 400000 in
/-- The degree-one Kummer embedding intertwines the dual Tate actions of both
arithmetic automorphisms and geometric endomorphisms. -/
theorem exists_equivariant_tate_cohomology_embedding
    {F L : Type} [Field F] [CharZero F] [Field L] [Algebra F L] [IsAlgClosed L]
    (A : SAV.AbVar F) {G : AGp (Sp L)}
    (a : AGp.Cart (Sp.map (algebraMap F L)) G (model A))
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (g : Gal(L/F) → (G.alg.X ⟶ G.alg.X))
    (hg : ∀ τ, g τ ≫ G.alg.π = G.alg.π ≫ Sp.map (τ : Gal(L/F)).toRingHom)
    (hgf : ∀ τ, g τ ≫ a.alg.hom = a.alg.hom) :
    ∃ i : Dual ℚ_[ℓ] (V A L ℓ) →ₗ[ℚ_[ℓ]] ((Cell.single G.alg).ET ℓ 1),
      Function.Injective i ∧
        (∀ (τ : Gal(L/F)) χ,
          i ((linear A L ℓ (A.map τ.symm.toAlgHom)).dualMap χ) =
            (Cell.Along.single _ (g τ) (hg τ)).pullET ℓ 1 (i χ)) ∧
        ∀ (f : G.End) χ,
          i ((linear A L ℓ (geometricEnd A a f)).dualMap χ) =
            cohomologyEnd ℓ f (i χ) := by
  have hG : G.Good := (model_abVar A).toGood.of_cart a
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  obtain ⟨E, hE⟩ := exists_tateEquiv_intertwines_endomorphisms A ℓ (geometricPointEquiv A a)
  obtain ⟨j, hj, hj'⟩ := exists_equivariant_kummer_embedding
    (show (ℓ : L) ≠ 0 from Nat.cast_ne_zero.mpr hℓ.out.ne_zero) hG
  let b : (Cell.single G.alg).ET ℓ 1 ≃ₗ[ℚ_[ℓ]] Et.cohomQ G.alg.X ℓ 1 :=
    Cell.singleETX (SFT.forget (Sp L)) ℓ 1 G.alg
  let i := b.symm.toLinearMap ∘ₗ j ∘ₗ E.dualMap.toLinearMap
  have hi : Function.Injective i := b.symm.injective.comp (hj.comp E.dualMap.injective)
  refine ⟨i, hi, ?_, ?_⟩
  · intro τ χ
    obtain ⟨hm, ht⟩ := a.comm_galoisMultiplication_translation τ (g τ) (hg τ) (hgf τ)
    have hpt (x : G.ratPt) : geometricPointEquiv A a (a.galoisRatPt τ x) =
        A.map τ.symm.toAlgHom (geometricPointEquiv A a x) := by
      let e : G.ratPt ≃+ (model A).pt (base F L) :=
        a.pt (by rw [Sp.map_pt, Sp.toRingHom_pt]; rfl)
      change (points A L).symm
        (e (e.symm ((model A).map _ (base_map τ.symm.toAlgHom) (e x)))) = _
      rw [e.apply_symm_apply]
      exact points_symm A τ.symm.toAlgHom (e x)
    let ρ := (linear A L ℓ (A.map τ.symm.toAlgHom)).dualMap
    have hχ : E.dualMap (ρ χ) = (Tate.map ℓ (a.galoisRatPt τ)).dualMap (E.dualMap χ) := by
      exact LinearMap.ext fun t ↦ congrArg χ (hE _ _ hpt t).symm
    apply b.injective
    refine Eq.trans ?_ (singleETX_pull (g τ) (hg τ) ℓ (i χ)).symm
    change b (b.symm (j (E.dualMap (ρ χ)))) =
      Et.pullQ ℓ 1 (g τ) (b (b.symm (j (E.dualMap χ))))
    rw [b.apply_symm_apply, b.apply_symm_apply, hχ, hj' _ _ hm ht]
  · intro f χ
    obtain ⟨hm, ht⟩ := comm_endMultiplication_translation f
    have hpt (x : G.ratPt) : geometricPointEquiv A a (f.pt _ x) =
        geometricEnd A a f (geometricPointEquiv A a x) := by
      change _ = geometricPointEquiv A a
        (f.pt _ ((geometricPointEquiv A a).symm (geometricPointEquiv A a x)))
      rw [AddEquiv.symm_apply_apply]
    let ρ := (linear A L ℓ (geometricEnd A a f)).dualMap
    have hχ : E.dualMap (ρ χ) = (Tate.map ℓ (f.pt _)).dualMap (E.dualMap χ) := by
      exact LinearMap.ext fun t ↦ congrArg χ (hE _ _ hpt t).symm
    apply b.injective
    refine Eq.trans ?_ (singleETX_pull f.alg.hom (u := 𝟙 (Sp L))
      (by rw [Category.comp_id]; exact f.alg.over) ℓ (i χ)).symm
    change b (b.symm (j (E.dualMap (ρ χ)))) =
      Et.pullQ ℓ 1 f.alg.hom (b (b.symm (j (E.dualMap χ))))
    rw [b.apply_symm_apply, b.apply_symm_apply, hχ, hj' _ _ hm ht]

end SectionConjecture.Standard
