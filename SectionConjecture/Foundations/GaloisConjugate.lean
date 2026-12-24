import SectionConjecture.Foundations.DeckAction
import SectionConjecture.Standard.GaloisDescentHom
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Rigidity

/-!
# Galois conjugation of the action of automorphisms on a Jacobian

Item #637 of the Theorem 5.1 work list (#557). For `σ ∈ Gal(L/K)` and a scheme `W` over `K`,
`galoisConj W σ = id_W × Spec σ` is an automorphism of the scheme `W_L`, over `Spec σ` rather than
over `Spec L`. Conjugating by it moves morphisms, automorphisms and points over `L` to new ones
over `L`:
* `galoisConjHom σ f = galoisConj σ ≫ f ≫ galoisConj σ⁻¹` for `f : W_L → V_L` over `L`, and
  `galoisConjAut σ : Aut W_L ≃* Aut W_L`. A morphism is fixed by every `galoisConjHom σ` exactly
  when it satisfies the hypothesis of Galois descent (`existsUnique_galoisDescent_hom`,
  `galoisConjHom_eq_self_iff`);
* `galoisConjPoint σ y = Spec σ ≫ y ≫ galoisConj σ⁻¹` for an `L`-point `y` of `W`;
* `galoisConjHomAV σ f` for a homomorphism `f : A_L → B_L` of abelian varieties. It fixes the
  identity, so it is a homomorphism by rigidity (TauCeti's `Hom.equivPointed`), and
  `galoisConjEnd σ : End A_L ≃* End A_L`.

The coherence of Abel–Jacobi maps under base change (`abelJacobi_baseChange`) gives
`abelJacobi_galoisConjPoint`: the Abel–Jacobi map at `σ(y)` is the `σ`-conjugate of the map at `y`.
From it:
* `pushforwardAt_galoisConj`: `σ`-conjugation commutes with pushforward on Jacobians;
* `autAction_galoisConjAut`: `(σ τ σ⁻¹)_* = σ τ_* σ⁻¹` for an automorphism `τ` of `Y_L`.

In §5 (splitglobal.tex l.50–54) the deck group of `C_n/X` acts on `J_n` only over `K̄`, and the
factor `F_n` "is defined over `K` up to isogeny. The set is stable under `G_K` and unit powers, so
the sum of the character idempotents is rational and the resulting endomorphism up to isogeny
descends." `autAction_galoisConjAut` is how `G_K` acts on the image of the group ring there.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open Standard (galoisConj baseChangeField spec_map_galois_comp)
open scoped CategoryTheory.MonObj

variable {K L : Type} [Field K] [Field L] [Algebra K L]

local notation "sL" => Spec.map (CommRingCat.ofHom (algebraMap K L))
local notation "Sp(" σ ")" => Spec.map (CommRingCat.ofHom ((σ : L ≃ₐ[K] L) : L →+* L))

/-! ### The automorphisms `id × Spec σ` -/

namespace Standard

theorem spec_map_galois_mul (σ τ : L ≃ₐ[K] L) : Sp(σ) ≫ Sp(τ) = Sp(σ * τ) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2

theorem spec_map_galois_one : Sp((1 : L ≃ₐ[K] L)) = 𝟙 _ := by
  rw [show ((1 : L ≃ₐ[K] L) : L →+* L) = RingHom.id L from RingHom.ext fun _ ↦ rfl,
    CommRingCat.ofHom_id, Spec.map_id]

@[reassoc (attr := simp)]
theorem spec_map_galois_inv_mul (σ : L ≃ₐ[K] L) : Sp(σ⁻¹) ≫ Sp(σ) = 𝟙 _ := by
  rw [spec_map_galois_mul, inv_mul_cancel, spec_map_galois_one]

@[reassoc (attr := simp)]
theorem spec_map_galois_mul_inv (σ : L ≃ₐ[K] L) : Sp(σ) ≫ Sp(σ⁻¹) = 𝟙 _ := by
  rw [spec_map_galois_mul, mul_inv_cancel, spec_map_galois_one]

variable (W : Over (Spec (.of K)))

@[reassoc (attr := simp)]
theorem galoisConj_fst (σ : L ≃ₐ[K] L) :
    galoisConj W σ ≫ pullback.fst W.hom sL = pullback.fst W.hom sL := by
  simp only [galoisConj, pullback.lift_fst, Category.comp_id]

@[reassoc (attr := simp)]
theorem galoisConj_snd (σ : L ≃ₐ[K] L) :
    galoisConj W σ ≫ pullback.snd W.hom sL = pullback.snd W.hom sL ≫ Sp(σ) := by
  simp only [galoisConj, pullback.lift_snd]

theorem galoisConj_mul (σ τ : L ≃ₐ[K] L) :
    galoisConj W σ ≫ galoisConj W τ = galoisConj W (σ * τ) := by
  apply pullback.hom_ext
  · simp
  · simp only [Category.assoc, galoisConj_snd, galoisConj_snd_assoc, spec_map_galois_mul]

theorem galoisConj_one : galoisConj W (1 : L ≃ₐ[K] L) = 𝟙 _ := by
  apply pullback.hom_ext
  · simp
  · rw [galoisConj_snd, spec_map_galois_one, Category.comp_id, Category.id_comp]

@[reassoc (attr := simp)]
theorem galoisConj_inv_mul (σ : L ≃ₐ[K] L) : galoisConj W σ⁻¹ ≫ galoisConj W σ = 𝟙 _ := by
  rw [galoisConj_mul, inv_mul_cancel, galoisConj_one]

@[reassoc (attr := simp)]
theorem galoisConj_mul_inv (σ : L ≃ₐ[K] L) : galoisConj W σ ≫ galoisConj W σ⁻¹ = 𝟙 _ := by
  rw [galoisConj_mul, mul_inv_cancel, galoisConj_one]

end Standard

open Standard

/-- A morphism `W_L → V_L` over `L` commutes with the projections to `Spec L`. -/
@[reassoc]
theorem baseChangeField_w {W V : Over (Spec (.of K))}
    (f : baseChangeField L W ⟶ baseChangeField L V) :
    f.left ≫ pullback.snd V.hom sL = pullback.snd W.hom sL :=
  Over.w f

/-- An `L`-point of `W_L` is a section of the projection to `Spec L`. -/
@[reassoc]
theorem point_left_snd {W : Over (Spec (.of K))}
    (y : 𝟙_ (Over (Spec (.of L))) ⟶ baseChangeField L W) :
    y.left ≫ pullback.snd W.hom sL = 𝟙 _ :=
  Over.w y

/-! ### Conjugating morphisms, automorphisms and points over `L` -/

/-- The `σ`-conjugate `galoisConj σ ≫ f ≫ galoisConj σ⁻¹` of a morphism `f : W_L → V_L` over `L`,
again a morphism over `L`. -/
def galoisConjHom (σ : L ≃ₐ[K] L) {W V : Over (Spec (.of K))}
    (f : baseChangeField L W ⟶ baseChangeField L V) : baseChangeField L W ⟶ baseChangeField L V :=
  Over.homMk (galoisConj W σ ≫ f.left ≫ galoisConj V σ⁻¹) (by
    change (_ ≫ _ ≫ _) ≫ pullback.snd V.hom sL = pullback.snd W.hom sL
    simp only [Category.assoc, galoisConj_snd, baseChangeField_w_assoc, galoisConj_snd_assoc,
      spec_map_galois_mul_inv, Category.comp_id])

section galoisConjHom

variable (σ τ : L ≃ₐ[K] L) {W V U : Over (Spec (.of K))}

@[simp]
theorem galoisConjHom_left (f : baseChangeField L W ⟶ baseChangeField L V) :
    (galoisConjHom σ f).left = galoisConj W σ ≫ f.left ≫ galoisConj V σ⁻¹ :=
  rfl

@[simp]
theorem galoisConjHom_id : galoisConjHom σ (𝟙 (baseChangeField L W)) = 𝟙 _ := by
  ext1
  simp

theorem galoisConjHom_comp (f : baseChangeField L W ⟶ baseChangeField L V)
    (g : baseChangeField L V ⟶ baseChangeField L U) :
    galoisConjHom σ (f ≫ g) = galoisConjHom σ f ≫ galoisConjHom σ g := by
  ext1
  simp

theorem galoisConjHom_mul (f : baseChangeField L W ⟶ baseChangeField L V) :
    galoisConjHom (σ * τ) f = galoisConjHom σ (galoisConjHom τ f) := by
  ext1
  simp only [galoisConjHom_left, Category.assoc, mul_inv_rev, ← galoisConj_mul]

@[simp]
theorem galoisConjHom_one (f : baseChangeField L W ⟶ baseChangeField L V) :
    galoisConjHom 1 f = f := by
  ext1
  simp [galoisConj_one]

@[simp]
theorem galoisConjHom_inv_galoisConjHom (f : baseChangeField L W ⟶ baseChangeField L V) :
    galoisConjHom σ⁻¹ (galoisConjHom σ f) = f := by
  rw [← galoisConjHom_mul, inv_mul_cancel, galoisConjHom_one]

@[simp]
theorem galoisConjHom_galoisConjHom_inv (f : baseChangeField L W ⟶ baseChangeField L V) :
    galoisConjHom σ (galoisConjHom σ⁻¹ f) = f := by
  rw [← galoisConjHom_mul, mul_inv_cancel, galoisConjHom_one]

/-- A morphism over `L` is fixed by `σ`-conjugation exactly when it commutes with the
automorphisms `galoisConj σ`, as in the hypothesis of `existsUnique_galoisDescent_hom`. -/
theorem galoisConjHom_eq_self_iff (f : baseChangeField L W ⟶ baseChangeField L V) :
    galoisConjHom σ f = f ↔ galoisConj W σ ≫ f.left = f.left ≫ galoisConj V σ := by
  constructor
  · intro h
    have h' := congrArg (fun g ↦ g.left ≫ galoisConj V σ) h
    simpa using h'
  · intro h
    ext1
    simp [reassoc_of% h]

end galoisConjHom

/-- **Galois conjugation of automorphisms over `L`**: `τ ↦ galoisConj σ ≫ τ ≫ galoisConj σ⁻¹`. -/
def galoisConjAut (σ : L ≃ₐ[K] L) (W : Over (Spec (.of K))) :
    Aut (baseChangeField L W) ≃* Aut (baseChangeField L W) where
  toFun τ := (⟨galoisConjHom σ τ.hom, galoisConjHom σ τ.inv,
    by rw [← galoisConjHom_comp, τ.hom_inv_id, galoisConjHom_id],
    by rw [← galoisConjHom_comp, τ.inv_hom_id, galoisConjHom_id]⟩ :
      baseChangeField L W ≅ baseChangeField L W)
  invFun τ := (⟨galoisConjHom σ⁻¹ τ.hom, galoisConjHom σ⁻¹ τ.inv,
    by rw [← galoisConjHom_comp, τ.hom_inv_id, galoisConjHom_id],
    by rw [← galoisConjHom_comp, τ.inv_hom_id, galoisConjHom_id]⟩ :
      baseChangeField L W ≅ baseChangeField L W)
  left_inv τ := Iso.ext (galoisConjHom_inv_galoisConjHom σ τ.hom)
  right_inv τ := Iso.ext (galoisConjHom_galoisConjHom_inv σ τ.hom)
  map_mul' τ₁ τ₂ := Iso.ext (galoisConjHom_comp σ τ₂.hom τ₁.hom)

@[simp]
theorem galoisConjAut_hom (σ : L ≃ₐ[K] L) {W : Over (Spec (.of K))}
    (τ : Aut (baseChangeField L W)) : (galoisConjAut σ W τ).hom = galoisConjHom σ τ.hom :=
  rfl

/-- The `σ`-conjugate `Spec σ ≫ y ≫ galoisConj σ⁻¹` of an `L`-point `y` of `W_L`. -/
def galoisConjPoint (σ : L ≃ₐ[K] L) {W : Over (Spec (.of K))}
    (y : 𝟙_ (Over (Spec (.of L))) ⟶ baseChangeField L W) :
    𝟙_ (Over (Spec (.of L))) ⟶ baseChangeField L W :=
  Over.homMk (Sp(σ) ≫ y.left ≫ galoisConj W σ⁻¹) (by
    change (_ ≫ _ ≫ _) ≫ pullback.snd W.hom sL = 𝟙 _
    simp only [Category.assoc, galoisConj_snd, point_left_snd_assoc, spec_map_galois_mul_inv])

section galoisConjPoint

variable (σ : L ≃ₐ[K] L) {W V : Over (Spec (.of K))}

@[simp]
theorem galoisConjPoint_left (y : 𝟙_ (Over (Spec (.of L))) ⟶ baseChangeField L W) :
    (galoisConjPoint σ y).left = Sp(σ) ≫ y.left ≫ galoisConj W σ⁻¹ :=
  rfl

theorem galoisConjPoint_left_galoisConj (y : 𝟙_ (Over (Spec (.of L))) ⟶ baseChangeField L W) :
    (galoisConjPoint σ y).left ≫ galoisConj W σ = Sp(σ) ≫ y.left := by
  simp

theorem galoisConjPoint_comp (y : 𝟙_ (Over (Spec (.of L))) ⟶ baseChangeField L W)
    (f : baseChangeField L W ⟶ baseChangeField L V) :
    galoisConjPoint σ (y ≫ f) = galoisConjPoint σ y ≫ galoisConjHom σ f := by
  ext1
  simp

end galoisConjPoint

/-! ### Conjugating homomorphisms of abelian varieties

`(A.baseChange L).toOver` is `baseChangeField L A.toOver` only after unfolding
`AbelianVariety.baseChange`, so the unit and the homomorphisms of `A_L` are first retyped
(`unitBC`, `toBCHom`). -/

/-- The base change `y_L` of a `K`-point `y` of `W` is fixed by `galoisConj σ`. -/
theorem baseChangePoint_galoisConj {W : Over (Spec (.of K))} (y : 𝟙_ (Over (Spec (.of K))) ⟶ W)
    (σ : L ≃ₐ[K] L) :
    (Functor.LaxMonoidal.ε (Over.pullback sL) ≫ (Over.pullback sL).map y).left ≫
        galoisConj W σ =
      Sp(σ) ≫ (Functor.LaxMonoidal.ε (Over.pullback sL) ≫ (Over.pullback sL).map y).left := by
  have hε : (Functor.LaxMonoidal.ε (Over.pullback sL)).left ≫
      pullback.fst (𝟙_ (Over (Spec (.of K)))).hom sL = sL := by
    rw [Over.ε_pullback_left, IsIso.inv_comp_eq]
    exact (Category.comp_id _).symm.trans pullback.condition
  have hm : ((Over.pullback sL).map y).left ≫ pullback.fst W.hom sL =
      pullback.fst (𝟙_ (Over (Spec (.of K)))).hom sL ≫ y.left := by
    simp only [Over.pullback_map_left]
    exact pullback.lift_fst _ _ _
  have hfst : (Functor.LaxMonoidal.ε (Over.pullback sL) ≫ (Over.pullback sL).map y).left ≫
      pullback.fst W.hom sL = sL ≫ y.left := by
    rw [Over.comp_left, Category.assoc, hm, ← Category.assoc, hε]
  apply pullback.hom_ext
  · rw [Category.assoc, galoisConj_fst, hfst, Category.assoc, hfst, ← Category.assoc,
      spec_map_galois_comp]
  · rw [Category.assoc, galoisConj_snd, point_left_snd_assoc, Category.assoc, point_left_snd]
    exact (Category.comp_id _).symm

section AbelianVariety

variable {A B C : AbelianVariety K}

/-- The identity of `A_L`, as an `L`-point of `baseChangeField L A.toOver`. -/
abbrev unitBC (A : AbelianVariety K) : 𝟙_ (Over (Spec (.of L))) ⟶ baseChangeField L A.toOver :=
  η[(A.baseChange L).toOver]

/-- A homomorphism `A_L → B_L`, as a morphism `baseChangeField L A.toOver ⟶ baseChangeField L
B.toOver` over `L`. -/
abbrev toBCHom (f : A.baseChange L ⟶ B.baseChange L) :
    baseChangeField L A.toOver ⟶ baseChangeField L B.toOver :=
  Hom.toOverHom f

@[reassoc]
theorem unitBC_toBCHom (f : A.baseChange L ⟶ B.baseChange L) :
    unitBC A ≫ toBCHom f = unitBC B :=
  Hom.one_hom f

theorem unitBC_eq (A : AbelianVariety K) :
    unitBC (L := L) A =
      Functor.LaxMonoidal.ε (Over.pullback sL) ≫ (Over.pullback sL).map η[A.toOver] := by
  have h := baseChange_one A L
  rw [show eqToHom (baseChange_toOver A L) = 𝟙 _ from rfl] at h
  exact (Category.comp_id _).symm.trans h

/-- The identity of `A_L` is fixed by `galoisConj σ`. -/
theorem unitBC_left_galoisConj (A : AbelianVariety K) (σ : L ≃ₐ[K] L) :
    (unitBC A).left ≫ galoisConj A.toOver σ = Sp(σ) ≫ (unitBC (L := L) A).left := by
  rw [unitBC_eq]
  exact baseChangePoint_galoisConj η[A.toOver] σ

/-- **Galois conjugation of homomorphisms** `A_L → B_L`. The conjugate morphism over `L` fixes
the identity, so it is a homomorphism by rigidity (`Hom.equivPointed`). -/
def galoisConjHomAV (σ : L ≃ₐ[K] L) (f : A.baseChange L ⟶ B.baseChange L) :
    A.baseChange L ⟶ B.baseChange L :=
  (Hom.equivPointed _ _).symm ⟨galoisConjHom σ (toBCHom f), by
    have h : unitBC A ≫ galoisConjHom σ (toBCHom f) = unitBC B := by
      ext1
      rw [Over.comp_left, galoisConjHom_left, ← Category.assoc, unitBC_left_galoisConj,
        Category.assoc, ← Category.assoc (unitBC A).left, ← Over.comp_left, unitBC_toBCHom,
        unitBC_left_galoisConj, spec_map_galois_mul_inv_assoc]
    exact h⟩

variable (σ τ : L ≃ₐ[K] L)

@[simp]
theorem toBCHom_galoisConjHomAV (f : A.baseChange L ⟶ B.baseChange L) :
    toBCHom (galoisConjHomAV σ f) = galoisConjHom σ (toBCHom f) :=
  Hom.toOverHom_equivPointed_symm_apply _

theorem toBCHom_comp (f : A.baseChange L ⟶ B.baseChange L) (g : B.baseChange L ⟶ C.baseChange L) :
    toBCHom (f ≫ g) = toBCHom f ≫ toBCHom g :=
  Hom.toOverHom_comp f g

@[simp]
theorem galoisConjHomAV_id : galoisConjHomAV σ (𝟙 (A.baseChange L)) = 𝟙 _ :=
  Hom.toOverHom_injective (by
    change toBCHom (galoisConjHomAV σ (𝟙 (A.baseChange L))) = 𝟙 (baseChangeField L A.toOver)
    rw [toBCHom_galoisConjHomAV]
    exact galoisConjHom_id σ)

theorem galoisConjHomAV_comp (f : A.baseChange L ⟶ B.baseChange L)
    (g : B.baseChange L ⟶ C.baseChange L) :
    galoisConjHomAV σ (f ≫ g) = galoisConjHomAV σ f ≫ galoisConjHomAV σ g :=
  Hom.toOverHom_injective (by
    change toBCHom (galoisConjHomAV σ (f ≫ g)) =
      toBCHom (galoisConjHomAV σ f ≫ galoisConjHomAV σ g)
    rw [toBCHom_comp, toBCHom_galoisConjHomAV, toBCHom_galoisConjHomAV, toBCHom_galoisConjHomAV,
      toBCHom_comp, galoisConjHom_comp])

theorem galoisConjHomAV_mul (f : A.baseChange L ⟶ B.baseChange L) :
    galoisConjHomAV (σ * τ) f = galoisConjHomAV σ (galoisConjHomAV τ f) :=
  Hom.toOverHom_injective (by
    change toBCHom (galoisConjHomAV (σ * τ) f) = toBCHom (galoisConjHomAV σ (galoisConjHomAV τ f))
    rw [toBCHom_galoisConjHomAV, toBCHom_galoisConjHomAV, toBCHom_galoisConjHomAV,
      galoisConjHom_mul])

@[simp]
theorem galoisConjHomAV_one (f : A.baseChange L ⟶ B.baseChange L) :
    galoisConjHomAV 1 f = f :=
  Hom.toOverHom_injective (by
    change toBCHom (galoisConjHomAV 1 f) = toBCHom f
    rw [toBCHom_galoisConjHomAV, galoisConjHom_one])

variable (A) in
/-- **Galois conjugation of endomorphisms** of `A_L`, as a multiplicative equivalence. -/
def galoisConjEnd :
    AbelianVariety.End (A.baseChange L) ≃* AbelianVariety.End (A.baseChange L) where
  toFun e := End.ofHom (galoisConjHomAV σ (End.toHom e))
  invFun e := End.ofHom (galoisConjHomAV σ⁻¹ (End.toHom e))
  left_inv e := by
    simp only [End.toHom_ofHom, ← galoisConjHomAV_mul, inv_mul_cancel, galoisConjHomAV_one,
      End.ofHom_toHom]
  right_inv e := by
    simp only [End.toHom_ofHom, ← galoisConjHomAV_mul, mul_inv_cancel, galoisConjHomAV_one,
      End.ofHom_toHom]
  map_mul' x y := by
    simp only [End.toHom_mul, galoisConjHomAV_comp, End.ofHom_comp]

theorem toHom_galoisConjEnd (e : AbelianVariety.End (A.baseChange L)) :
    End.toHom (galoisConjEnd A σ e) = galoisConjHomAV σ (End.toHom e) :=
  rfl

end AbelianVariety

/-! ### Abel–Jacobi maps, pushforward and the action of automorphisms -/

namespace SmoothProjCurve

variable {X Y : SmoothProjCurve K}

theorem baseChangeProj_galois (W : Over (Spec (.of K))) (σ : L ≃ₐ[K] L) :
    baseChangeProj W (σ : L →ₐ[K] L) = galoisConj W σ :=
  rfl

namespace AbelJacobiSystem

/-- The Abel–Jacobi map at `y`, as a morphism `X_L ⟶ baseChangeField L J.toOver` over `L`. -/
abbrev abelJacobiBC (𝒥 : X.AbelJacobiSystem) (L : Type) [Field L] [Algebra K L] (y : X.Point L) :
    X.baseChange L ⟶ baseChangeField L 𝒥.J.toOver :=
  𝒥.abelJacobi L y

theorem abelJacobiBC_pushforwardAt (𝒥Y : Y.AbelJacobiSystem) (𝒥X : X.AbelJacobiSystem)
    (π : Y.baseChange L ⟶ X.baseChange L) (y₀ : Y.Point L) :
    𝒥Y.abelJacobiBC L y₀ ≫ toBCHom (𝒥Y.pushforwardAt 𝒥X L π y₀) =
      π ≫ 𝒥X.abelJacobiBC L (y₀ ≫ π) :=
  abelJacobi_pushforwardAt 𝒥Y 𝒥X L π y₀

variable (σ : L ≃ₐ[K] L)

/-- The base-change coherence of an Abel–Jacobi system along `σ : L → L`: if `y'` lies over `y`
along `σ`, then `galoisConj σ` carries the Abel–Jacobi map at `y` to the one at `y'`. -/
theorem galoisConj_abelJacobi (𝒥 : X.AbelJacobiSystem) (y y' : X.Point L)
    (hy : y'.left ≫ galoisConj X.toOver σ = Sp(σ) ≫ y.left) :
    galoisConj X.toOver σ ≫ (𝒥.abelJacobiBC L y).left =
      (𝒥.abelJacobiBC L y').left ≫ galoisConj 𝒥.J.toOver σ := by
  have h := 𝒥.abelJacobi_baseChange L L (σ : L →ₐ[K] L) y y' hy
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, galoisConj_fst]
    exact h
  · rw [Category.assoc, Category.assoc, galoisConj_snd, baseChangeField_w, galoisConj_snd,
      baseChangeField_w_assoc]

/-- **The Abel–Jacobi map at a conjugate point** is the conjugate of the Abel–Jacobi map. -/
theorem abelJacobiBC_galoisConjPoint (𝒥 : X.AbelJacobiSystem) (y : X.Point L) :
    𝒥.abelJacobiBC L (galoisConjPoint σ y) = galoisConjHom σ (𝒥.abelJacobiBC L y) := by
  ext1
  rw [galoisConjHom_left, ← Category.assoc,
    galoisConj_abelJacobi σ 𝒥 y _ (galoisConjPoint_left_galoisConj σ y), Category.assoc,
    galoisConj_mul_inv, Category.comp_id]

/-- **Galois conjugation commutes with pushforward on Jacobians.** -/
theorem pushforwardAt_galoisConj (𝒥Y : Y.AbelJacobiSystem) (𝒥X : X.AbelJacobiSystem)
    (π : Y.baseChange L ⟶ X.baseChange L) (y₀ : Y.Point L) :
    galoisConjHomAV σ (𝒥Y.pushforwardAt 𝒥X L π y₀) =
      𝒥Y.pushforwardAt 𝒥X L (galoisConjHom σ π) (galoisConjPoint σ y₀) := by
  apply (𝒥Y.isAlbanese L (galoisConjPoint σ y₀)).hom_ext
  change 𝒥Y.abelJacobiBC L (galoisConjPoint σ y₀) ≫
      toBCHom (galoisConjHomAV σ (𝒥Y.pushforwardAt 𝒥X L π y₀)) =
    𝒥Y.abelJacobiBC L (galoisConjPoint σ y₀) ≫
      toBCHom (𝒥Y.pushforwardAt 𝒥X L (galoisConjHom σ π) (galoisConjPoint σ y₀))
  rw [abelJacobiBC_pushforwardAt, toBCHom_galoisConjHomAV, abelJacobiBC_galoisConjPoint,
    ← galoisConjHom_comp, abelJacobiBC_pushforwardAt, galoisConjHom_comp,
    ← abelJacobiBC_galoisConjPoint, galoisConjPoint_comp]

/-- **Galois compatibility of the action of automorphisms**: for `σ ∈ Gal(L/K)` and an
automorphism `τ` of `Y_L`, `(σ τ σ⁻¹)_* = σ τ_* σ⁻¹` on `(J_Y)_L`. -/
theorem autAction_galoisConjAut (𝒥 : Y.AbelJacobiSystem) (y₀ : Y.Point L)
    (τ : Aut (Y.baseChange L)) :
    𝒥.autAction L y₀ (galoisConjAut σ Y.toOver τ) =
      galoisConjEnd 𝒥.J σ (𝒥.autAction L y₀ τ) := by
  apply End.toHom_injective
  rw [toHom_galoisConjEnd, autAction_apply, autAction_apply, galoisConjAut_hom,
    pushforwardAt_galoisConj]
  exact pushforwardAt_eq 𝒥 𝒥 L _ _ _

end AbelJacobiSystem

end SmoothProjCurve

end SectionConjecture
