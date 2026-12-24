import SectionConjecture.Foundations.GaloisConjugate

/-!
# Descent of Galois-stable endomorphisms of Jacobians

Item A5 of the Theorem 5.1 work list (#557, #583), second part (A5-ii). In §5 (splitglobal.tex
l.50–54) the factor `F_n` "is defined over `K` up to isogeny. The set is stable under `G_K` and
unit powers, so the sum of the character idempotents is rational and the resulting endomorphism
up to isogeny descends." Here the endomorphism is `ρ(ε)` for an element `ε` of the integral group
ring of a group `G` of automorphisms of `Y_L`, acting through `groupRingAction` (#580). If `G` is
stable under Galois conjugation and `ε` is fixed by the induced action, `ρ(ε)` is the base change
of a unique endomorphism of `J_Y` over `K`. No isogeny is needed for an integral `ε`, such as
`|T| · e_R` (`retainedNum`, #646).

* `galoisConjHom_mul_hom`, `galoisConjHomAV_mul_hom`: Galois conjugation respects the group law
  of `A_L`, so `galoisConjEndRing σ : End A_L ≃+* End A_L`;
* `existsUnique_baseChange_eq_of_galoisConj`: a homomorphism `A_L → B_L` fixed by every
  `galoisConjHomAV σ` is the base change of a unique homomorphism `A → B`. This is Galois descent
  of morphisms (`existsUnique_galoisDescent_hom`, A4c) together with rigidity;
* `galoisConjEndRing_groupRingAction`: `σ ρ(ε) σ⁻¹ = ρ(σ · ε)`;
* `existsUnique_baseChange_eq_groupRingAction`: the descent of `ρ(ε)` for Galois-fixed `ε`.

The same statements apply to the rational projector `E` of §4 (splitlocal.tex l.63–74).
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open Standard (galoisConj baseChangeField spec_map_galois_comp galoisConj_fst galoisConj_snd
  galoisConj_fst_assoc galoisConj_snd_assoc galoisConj_mul_inv)
open scoped CategoryTheory.MonObj CategoryTheory.Obj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

variable {K L : Type} [Field K] [Field L] [Algebra K L]

local notation "sL" => Spec.map (CommRingCat.ofHom (algebraMap K L))
local notation "Sp(" σ ")" => Spec.map (CommRingCat.ofHom ((σ : L ≃ₐ[K] L) : L →+* L))

@[reassoc]
theorem pullback_map_left_fst {W V : Over (Spec (.of K))} (h : W ⟶ V) :
    ((Over.pullback sL).map h).left ≫ pullback.fst V.hom sL = pullback.fst W.hom sL ≫ h.left := by
  simp only [Over.pullback_map_left]
  exact pullback.lift_fst _ _ _

@[reassoc]
theorem pullback_map_left_snd {W V : Over (Spec (.of K))} (h : W ⟶ V) :
    ((Over.pullback sL).map h).left ≫ pullback.snd V.hom sL = pullback.snd W.hom sL := by
  simp only [Over.pullback_map_left]
  exact pullback.lift_snd _ _ _

/-- `galoisConj` commutes with base changes of morphisms over `K`. -/
@[reassoc]
theorem galoisConj_naturality {W V : Over (Spec (.of K))} (h : W ⟶ V) (σ : L ≃ₐ[K] L) :
    galoisConj W σ ≫ ((Over.pullback sL).map h).left =
      ((Over.pullback sL).map h).left ≫ galoisConj V σ := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback_map_left_fst, galoisConj_fst_assoc, Category.assoc,
      galoisConj_fst, pullback_map_left_fst]
  · rw [Category.assoc, pullback_map_left_snd, galoisConj_snd, Category.assoc, galoisConj_snd,
      pullback_map_left_snd_assoc]

/-! ### Galois conjugation respects the group law -/

section GroupLaw

variable {A B : AbelianVariety K}

/-- A morphism into `V_L` over `L` commutes with the projections to `Spec L`. -/
@[reassoc]
theorem left_snd {T : Over (Spec (.of L))} {V : Over (Spec (.of K))}
    (f : T ⟶ baseChangeField L V) : f.left ≫ pullback.snd V.hom sL = T.hom :=
  Over.w f

/-- The group law of `B_L` is the base change of the group law of `B`; on
`baseChangeField L B.toOver` it is `Functor.monObjObj`. -/
theorem mul_baseChange_eq (B : AbelianVariety K) :
    μ[baseChangeField L B.toOver] =
      Functor.LaxMonoidal.μ (Over.pullback sL) B.toOver B.toOver ≫
        (Over.pullback sL).map μ[B.toOver] :=
  rfl

/-- The coordinate in `B` of a product of two morphisms into `B_L` is the product of their
coordinates. -/
theorem mul_left_fst {T : Over (Spec (.of L))} (f g : T ⟶ baseChangeField L B.toOver) :
    (f * g).left ≫ pullback.fst B.toOver.hom sL =
      pullback.lift (f.left ≫ pullback.fst B.toOver.hom sL) (g.left ≫ pullback.fst B.toOver.hom sL)
        (by rw [Category.assoc, Category.assoc, pullback.condition, left_snd_assoc,
          left_snd_assoc]) ≫ μ[B.toOver].left := by
  rw [CategoryTheory.Hom.mul_def, mul_baseChange_eq, Over.comp_left, Over.comp_left,
    Category.assoc, Category.assoc, pullback_map_left_fst, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_fst, Over.lift_left,
      pullback.lift_fst_assoc, pullback.lift_fst]
  · rw [Category.assoc, Category.assoc, Over.μ_pullback_left_fst_snd, Over.lift_left,
      pullback.lift_snd_assoc, pullback.lift_snd]

variable (σ : L ≃ₐ[K] L)

/-- **Galois conjugation respects products** of morphisms into `B_L`. -/
theorem galoisConjHom_mul_hom {W : Over (Spec (.of K))}
    (f g : baseChangeField L W ⟶ baseChangeField L B.toOver) :
    galoisConjHom σ (f * g) = galoisConjHom σ f * galoisConjHom σ g := by
  ext1
  apply pullback.hom_ext
  · rw [galoisConjHom_left, Category.assoc, Category.assoc, galoisConj_fst, mul_left_fst,
      mul_left_fst, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp only [galoisConjHom_left, Category.assoc, galoisConj_fst]
      erw [pullback.lift_fst, pullback.lift_fst]
    · simp only [galoisConjHom_left, Category.assoc, galoisConj_fst]
      erw [pullback.lift_snd, pullback.lift_snd]
  · rw [baseChangeField_w, left_snd]
    rfl

theorem galoisConjHomAV_mul_hom (f g : A.baseChange L ⟶ B.baseChange L) :
    galoisConjHomAV σ (f * g) = galoisConjHomAV σ f * galoisConjHomAV σ g := by
  apply Hom.toOverHom_injective
  change toBCHom (galoisConjHomAV σ (f * g)) =
    toBCHom (galoisConjHomAV σ f) * toBCHom (galoisConjHomAV σ g)
  rw [toBCHom_galoisConjHomAV, toBCHom_galoisConjHomAV, toBCHom_galoisConjHomAV,
    ← galoisConjHom_mul_hom]
  congr 1

variable (A) in
/-- **Galois conjugation of endomorphisms** of `A_L`, as a ring automorphism. -/
def galoisConjEndRing :
    AbelianVariety.End (A.baseChange L) ≃+* AbelianVariety.End (A.baseChange L) where
  __ := galoisConjEnd A σ
  map_add' x y := by
    apply End.toHom_injective
    change galoisConjHomAV σ (End.toHom (x + y)) =
      End.toHom (galoisConjEnd A σ x + galoisConjEnd A σ y)
    rw [End.toHom_add, End.toHom_add, galoisConjHomAV_mul_hom]
    rfl

@[simp]
theorem galoisConjEndRing_apply (e : AbelianVariety.End (A.baseChange L)) :
    galoisConjEndRing A σ e = galoisConjEnd A σ e :=
  rfl

end GroupLaw

/-! ### Descent -/

section Descent

variable {A B : AbelianVariety K}

theorem toBCHom_baseChange (g : A ⟶ B) :
    toBCHom (Hom.baseChange g L) = (Over.pullback sL).map (Hom.toOverHom g) := by
  rw [toBCHom, Hom.toOverHom_baseChange]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **Descent of homomorphisms of abelian varieties.** A homomorphism `A_L → B_L` fixed by Galois
conjugation is the base change of a unique homomorphism `A → B`. -/
theorem existsUnique_baseChange_eq_of_galoisConj [FiniteDimensional K L] [IsGalois K L]
    (f : A.baseChange L ⟶ B.baseChange L) (hf : ∀ σ : L ≃ₐ[K] L, galoisConjHomAV σ f = f) :
    ∃! g : A ⟶ B, Hom.baseChange g L = f := by
  have hf' : ∀ σ : L ≃ₐ[K] L,
      galoisConj A.toOver σ ≫ (toBCHom f).left = (toBCHom f).left ≫ galoisConj B.toOver σ :=
    fun σ ↦ (galoisConjHom_eq_self_iff σ (toBCHom f)).mp (by rw [← toBCHom_galoisConjHomAV, hf σ])
  obtain ⟨g, hg, hgu⟩ := Standard.existsUnique_galoisDescent_hom A.toOver B.toOver (toBCHom f) hf'
  have hη : η[A.toOver] ≫ g = η[B.toOver] := by
    obtain ⟨_, _, hu⟩ := Standard.existsUnique_galoisDescent_hom (L := L)
      (𝟙_ (Over (Spec (.of K)))) B.toOver ((Over.pullback sL).map η[B.toOver])
      (fun σ ↦ galoisConj_naturality η[B.toOver] σ)
    refine (hu _ ?_).trans (hu _ rfl).symm
    dsimp only
    rw [Functor.map_comp, hg]
    have h := unitBC_toBCHom (L := L) f
    rw [unitBC_eq, unitBC_eq, Category.assoc] at h
    exact (cancel_epi _).mp h
  refine ⟨(Hom.equivPointed A B).symm ⟨g, hη⟩, ?_, fun g' hg' ↦ ?_⟩
  · apply Hom.toOverHom_injective
    change toBCHom (Hom.baseChange _ L) = toBCHom f
    rw [toBCHom_baseChange, Hom.toOverHom_equivPointed_symm_apply, hg]
  · apply Hom.toOverHom_injective
    rw [Hom.toOverHom_equivPointed_symm_apply]
    apply hgu
    rw [← toBCHom_baseChange, hg']

end Descent

/-! ### The group ring of a Galois-stable group of automorphisms -/

namespace SmoothProjCurve.AbelJacobiSystem

variable {Y : SmoothProjCurve K}

theorem galoisConjAut_inv_apply (σ : L ≃ₐ[K] L) (W : Over (Spec (.of K)))
    (τ : Aut (baseChangeField L W)) : galoisConjAut σ⁻¹ W (galoisConjAut σ W τ) = τ := by
  apply Iso.ext
  rw [galoisConjAut_hom, galoisConjAut_hom, galoisConjHom_inv_galoisConjHom]

theorem galoisConjAut_apply_inv (σ : L ≃ₐ[K] L) (W : Over (Spec (.of K)))
    (τ : Aut (baseChangeField L W)) : galoisConjAut σ W (galoisConjAut σ⁻¹ W τ) = τ := by
  apply Iso.ext
  rw [galoisConjAut_hom, galoisConjAut_hom, galoisConjHom_galoisConjHom_inv]

/-- Galois conjugation on a subgroup `G` of `Aut Y_L` that it preserves. -/
def galoisConjSubgroup (σ : L ≃ₐ[K] L) (G : Subgroup (Aut (Y.baseChange L)))
    (hG : ∀ σ : L ≃ₐ[K] L, ∀ τ ∈ G, galoisConjAut σ Y.toOver τ ∈ G) : G ≃* G where
  toFun τ := ⟨galoisConjAut σ Y.toOver τ, hG σ τ τ.2⟩
  invFun τ := ⟨galoisConjAut σ⁻¹ Y.toOver τ, hG σ⁻¹ τ τ.2⟩
  left_inv τ := Subtype.ext (galoisConjAut_inv_apply σ Y.toOver τ)
  right_inv τ := Subtype.ext (galoisConjAut_apply_inv σ Y.toOver τ)
  map_mul' τ₁ τ₂ := Subtype.ext
    (map_mul (galoisConjAut σ Y.toOver) (τ₁ : Aut (Y.baseChange L)) (τ₂ : Aut (Y.baseChange L)))

@[simp]
theorem coe_galoisConjSubgroup (σ : L ≃ₐ[K] L) (G : Subgroup (Aut (Y.baseChange L)))
    (hG : ∀ σ : L ≃ₐ[K] L, ∀ τ ∈ G, galoisConjAut σ Y.toOver τ ∈ G) (τ : G) :
    (galoisConjSubgroup σ G hG τ : Aut (Y.baseChange L)) = galoisConjAut σ Y.toOver τ :=
  rfl

variable (𝒥 : Y.AbelJacobiSystem) (y₀ : Y.Point L) (G : Subgroup (Aut (Y.baseChange L)))
  (hG : ∀ σ : L ≃ₐ[K] L, ∀ τ ∈ G, galoisConjAut σ Y.toOver τ ∈ G)

/-- **Galois conjugation of the group ring action**: `σ ρ(ε) σ⁻¹ = ρ(σ · ε)`. -/
theorem galoisConjEndRing_groupRingAction (σ : L ≃ₐ[K] L) (ε : MonoidAlgebra ℤ G) :
    galoisConjEndRing 𝒥.J σ (𝒥.groupRingAction L y₀ G ε) =
      𝒥.groupRingAction L y₀ G
        (MonoidAlgebra.mapDomainRingHom ℤ (galoisConjSubgroup σ G hG : G →* G) ε) := by
  have h : (galoisConjEndRing 𝒥.J σ).toRingHom.comp (𝒥.groupRingAction L y₀ G).toRingHom =
      (𝒥.groupRingAction L y₀ G).toRingHom.comp
        (MonoidAlgebra.mapDomainRingHom ℤ (galoisConjSubgroup σ G hG : G →* G)) := by
    apply MonoidAlgebra.ringHom_ext
    · intro r
      simp [groupRingAction, MonoidAlgebra.lift_single]
    · intro τ
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.toRingHom_eq_coe, MonoidAlgebra.mapDomainRingHom_apply,
        MonoidAlgebra.mapDomain_single]
      rw [← MonoidAlgebra.of_apply, ← MonoidAlgebra.of_apply, groupRingAction_of,
        groupRingAction_of, galoisConjEndRing_apply, MonoidHom.coe_coe, coe_galoisConjSubgroup,
        autAction_galoisConjAut]
  exact congrArg (· ε) h

/-- **Descent of `ρ(ε)`** (A5-ii). If `G` is stable under Galois conjugation and `ε ∈ ℤ[G]` is
fixed by the induced action of `Gal(L/K)`, then `ρ(ε)` is the base change of a unique
endomorphism of `J_Y` over `K`. -/
theorem existsUnique_baseChange_eq_groupRingAction [FiniteDimensional K L] [IsGalois K L]
    (ε : MonoidAlgebra ℤ G)
    (hε : ∀ σ : L ≃ₐ[K] L,
      MonoidAlgebra.mapDomainRingHom ℤ (galoisConjSubgroup σ G hG : G →* G) ε = ε) :
    ∃! e : AbelianVariety.End 𝒥.J,
      Hom.baseChange (End.toHom e) L = End.toHom (𝒥.groupRingAction L y₀ G ε) := by
  obtain ⟨g, hg, hu⟩ := existsUnique_baseChange_eq_of_galoisConj
    (End.toHom (𝒥.groupRingAction L y₀ G ε)) (fun σ ↦ by
      rw [← toHom_galoisConjEnd, ← galoisConjEndRing_apply,
        galoisConjEndRing_groupRingAction 𝒥 y₀ G hG σ ε, hε σ])
  exact ⟨End.ofHom g, hg, fun e he ↦ End.toHom_injective (hu _ he)⟩

end SmoothProjCurve.AbelJacobiSystem

end SectionConjecture
