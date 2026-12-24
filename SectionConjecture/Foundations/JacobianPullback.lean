import SectionConjecture.Foundations.DeckAction

/-!
# Pullback on Jacobians along a quotient map

Item A4d of the Theorem 5.1 work list (#557, #581), second part. Let `π : Y_L → X_L` be a morphism
of curves over a field `L/K` and `G` a finite group of automorphisms of `Y_L` over `X_L`. When `π`
is the quotient by `G` for maps to abelian varieties (`IsQuotient`), the pullback
`π^* : (J_X)_L → (J_Y)_L` is the homomorphism through which `X_L → (J_Y)_L`,
`π(y) ↦ Σ_{τ ∈ G} [τ y] - Σ_{τ ∈ G} [τ y₀]`, factors by the Albanese property of `(J_X)_L`.

* `IsQuotient π G`: `G` acts over `X_L`, and `G`-invariant morphisms from `Y_L` to abelian
  varieties factor uniquely through `π`;
* `pullbackAt 𝒥X 𝒥Y L π G y₀ : (J_X)_L ⟶ (J_Y)_L`. It is defined for every `π` and `G` (as `1` if
  `π` is not a quotient), so that later definitions do not depend on a proof of `IsQuotient`;
* `pullbackAt_eq`: `π^*` does not depend on `y₀`;
* `pushforwardAt_comp_pullbackAt`: `π^* π_* = Σ_{τ ∈ G} τ_*`, also as
  `groupRingAction` of `Σ_{τ ∈ G} τ` (`ofHom_pushforwardAt_comp_pullbackAt`);
* `pullbackAt_comp_pushforwardAt`: `π_* π^* = [|G|]`.

Uses in the draft: `i_n a_n = p^f E` and `s_χ = a_n q_χ^*` with `Σ_χ s_χ t_χ = [p^{(c-1)b+f}]`
(§4, splitlocal.tex l.63–75 and l.157–173, "norm and pullback sum over `ker χ`").
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped CategoryTheory.MonObj CategoryTheory.Obj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

variable {K : Type} [Field K] {X Y : SmoothProjCurve K} {L : Type} [Field L] [Algebra K L]

/-! ### Finite products of morphisms into commutative group objects -/

section Prod

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C] {M N : C}
  [MonObj M] [IsCommMonObj M] [MonObj N] [IsCommMonObj N] {I : Type*}

theorem comp_prod {T Z : C} (f : T ⟶ Z) (s : Finset I) (g : I → (Z ⟶ M)) :
    f ≫ ∏ i ∈ s, g i = ∏ i ∈ s, (f ≫ g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, MonObj.comp_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, MonObj.comp_mul, ih]

theorem prod_comp {Z : C} (s : Finset I) (g : I → (Z ⟶ M)) (h : M ⟶ N) [IsMonHom h] :
    (∏ i ∈ s, g i) ≫ h = ∏ i ∈ s, (g i ≫ h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, MonObj.one_comp]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, MonObj.mul_comp, ih]

/-- Normalizing `F` to vanish at `y` ignores constant factors. -/
theorem div_const_normalize {M Z : C} [GrpObj M] [IsCommMonObj M] (F : Z ⟶ M) (k : 𝟙_ C ⟶ M)
    (y : 𝟙_ C ⟶ Z) :
    F / (toUnit Z ≫ k) / (toUnit Z ≫ y ≫ (F / (toUnit Z ≫ k))) = F / (toUnit Z ≫ y ≫ F) := by
  rw [GrpObj.comp_div y, comp_toUnit_assoc, toUnit_unit, Category.id_comp, GrpObj.comp_div,
    div_div_div_cancel_right]

end Prod

theorem toOverHom_finsetProd {A B : AbelianVariety L} {I : Type*} (s : Finset I)
    (φ : I → (A ⟶ B)) : Hom.toOverHom (∏ i ∈ s, φ i) = ∏ i ∈ s, Hom.toOverHom (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Hom.toOverHom_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Hom.toOverHom_mul, ih]

theorem toOverHom_pow {A B : AbelianVariety L} (φ : A ⟶ B) (n : ℕ) :
    Hom.toOverHom (φ ^ n) = Hom.toOverHom φ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Hom.toOverHom_one]
  | succ n ih => rw [pow_succ, pow_succ, Hom.toOverHom_mul, ih]

/-! ### Quotients -/

/-- **`π : Y_L → X_L` is the quotient by `G` for maps to abelian varieties**: `G` acts over `X_L`,
and every `G`-invariant morphism from `Y_L` to an abelian variety over `L` factors uniquely
through `π`. For a finite étale Galois cover with group `G` this holds by descent along `π`. -/
structure IsQuotient (π : Y.baseChange L ⟶ X.baseChange L)
    (G : Subgroup (Aut (Y.baseChange L))) : Prop where
  le_deck : G ≤ deckSubgroup π
  existsUnique_desc (A : AbelianVariety L) (f : Y.baseChange L ⟶ A.toOver)
    (hf : ∀ τ ∈ G, τ.hom ≫ f = f) : ∃! g : X.baseChange L ⟶ A.toOver, π ≫ g = f

namespace IsQuotient

variable {π : Y.baseChange L ⟶ X.baseChange L} {G : Subgroup (Aut (Y.baseChange L))}

theorem comp_eq (h : IsQuotient π G) {τ : Aut (Y.baseChange L)} (hτ : τ ∈ G) :
    τ.hom ≫ π = π :=
  h.le_deck hτ

/-- The morphism through which a `G`-invariant morphism factors. -/
def desc (h : IsQuotient π G) {A : AbelianVariety L} (f : Y.baseChange L ⟶ A.toOver)
    (hf : ∀ τ ∈ G, τ.hom ≫ f = f) : X.baseChange L ⟶ A.toOver :=
  (h.existsUnique_desc A f hf).exists.choose

@[reassoc (attr := simp)]
theorem fac (h : IsQuotient π G) {A : AbelianVariety L} (f : Y.baseChange L ⟶ A.toOver)
    (hf : ∀ τ ∈ G, τ.hom ≫ f = f) : π ≫ h.desc f hf = f :=
  (h.existsUnique_desc A f hf).exists.choose_spec

/-- Morphisms from `X_L` to an abelian variety are determined by their composites with `π`. -/
theorem hom_ext (h : IsQuotient π G) {A : AbelianVariety L} {g₁ g₂ : X.baseChange L ⟶ A.toOver}
    (e : π ≫ g₁ = π ≫ g₂) : g₁ = g₂ :=
  (h.existsUnique_desc A (π ≫ g₂) fun τ hτ ↦ by rw [← Category.assoc, h.comp_eq hτ]).unique e rfl

end IsQuotient

namespace AbelJacobiSystem

variable (𝒥X : X.AbelJacobiSystem) (𝒥Y : Y.AbelJacobiSystem) (L)

/-! ### The trace of the Abel–Jacobi map -/

/-- `y ↦ Σ_{τ ∈ G} [τ y - y₀]`, the sum of the Abel–Jacobi map of `Y` at `y₀` over the
`G`-orbit. -/
def orbitSum (G : Subgroup (Aut (Y.baseChange L))) [Fintype G] (y₀ : Y.Point L) :
    Y.baseChange L ⟶ (𝒥Y.J.baseChange L).toOver :=
  ∏ τ : G, (τ.val.hom ≫ 𝒥Y.abelJacobi L y₀)

/-- `y ↦ Σ_{τ ∈ G} [τ y] - Σ_{τ ∈ G} [τ y₀]`: the orbit sum, normalized to vanish at `y₀`. -/
def traceAJ (G : Subgroup (Aut (Y.baseChange L))) [Fintype G] (y₀ : Y.Point L) :
    Y.baseChange L ⟶ (𝒥Y.J.baseChange L).toOver :=
  𝒥Y.orbitSum L G y₀ / (toUnit _ ≫ y₀ ≫ 𝒥Y.orbitSum L G y₀)

variable {L}

theorem orbitSum_invariant (G : Subgroup (Aut (Y.baseChange L))) [Fintype G] (y₀ : Y.Point L)
    {σ : Aut (Y.baseChange L)} (hσ : σ ∈ G) :
    σ.hom ≫ 𝒥Y.orbitSum L G y₀ = 𝒥Y.orbitSum L G y₀ := by
  rw [orbitSum, comp_prod]
  refine Fintype.prod_equiv (Equiv.mulRight ⟨σ, hσ⟩) _ _ fun τ ↦ ?_
  change σ.hom ≫ τ.val.hom ≫ _ = (σ.hom ≫ τ.val.hom) ≫ _
  rw [Category.assoc]

theorem traceAJ_invariant (G : Subgroup (Aut (Y.baseChange L))) [Fintype G] (y₀ : Y.Point L) :
    ∀ σ ∈ G, σ.hom ≫ 𝒥Y.traceAJ L G y₀ = 𝒥Y.traceAJ L G y₀ := fun σ hσ ↦ by
  rw [traceAJ, GrpObj.comp_div, orbitSum_invariant 𝒥Y G y₀ hσ, comp_toUnit_assoc]

theorem point_traceAJ (G : Subgroup (Aut (Y.baseChange L))) [Fintype G] (y₀ : Y.Point L) :
    y₀ ≫ 𝒥Y.traceAJ L G y₀ = η[(𝒥Y.J.baseChange L).toOver] := by
  rw [traceAJ, GrpObj.comp_div, comp_toUnit_assoc, toUnit_unit, Category.id_comp, div_self',
    Hom.one_def, toUnit_unit, Category.id_comp]

/-- Changing the base point of the orbit sum multiplies it by a constant. -/
theorem orbitSum_eq (G : Subgroup (Aut (Y.baseChange L))) [Fintype G] (y₀ y₁ : Y.Point L) :
    𝒥Y.orbitSum L G y₁ =
      𝒥Y.orbitSum L G y₀ / (toUnit _ ≫ ∏ _τ : G, (y₁ ≫ 𝒥Y.abelJacobi L y₀)) := by
  simp only [orbitSum, 𝒥Y.abelJacobi_translate L y₀ y₁, GrpObj.comp_div, comp_toUnit_assoc]
  rw [Finset.prod_div_distrib, comp_prod]

/-- Changing the base point of `traceAJ` normalizes it at the new point. -/
theorem traceAJ_eq (G : Subgroup (Aut (Y.baseChange L))) [Fintype G] (y₀ y₁ : Y.Point L) :
    𝒥Y.traceAJ L G y₁ = 𝒥Y.traceAJ L G y₀ / (toUnit _ ≫ y₁ ≫ 𝒥Y.traceAJ L G y₀) := by
  rw [traceAJ, traceAJ, orbitSum_eq 𝒥Y G y₀ y₁, div_const_normalize, div_const_normalize]

/-! ### The pullback -/

open Classical in
/-- **Pullback on Jacobians along a quotient map**, at a point `y₀ ∈ Y(L)`. If `π` is the
quotient by `G` (`IsQuotient`), it is the homomorphism `π^* : (J_X)_L → (J_Y)_L` through which
`π(y) ↦ Σ_{τ ∈ G} [τ y] - Σ_{τ ∈ G} [τ y₀]` factors, by the Albanese property of `(J_X)_L` at
`π(y₀)`. Otherwise it is `1`, the zero homomorphism; so it is defined without a proof of
`IsQuotient`. -/
def pullbackAt (π : Y.baseChange L ⟶ X.baseChange L) (G : Subgroup (Aut (Y.baseChange L)))
    [Fintype G] (y₀ : Y.Point L) : 𝒥X.J.baseChange L ⟶ 𝒥Y.J.baseChange L :=
  if h : IsQuotient π G then
    (𝒥X.isAlbanese L (y₀ ≫ π)).lift (h.desc (𝒥Y.traceAJ L G y₀) (𝒥Y.traceAJ_invariant G y₀))
      (by rw [Category.assoc, h.fac, point_traceAJ])
  else 1

variable {π : Y.baseChange L ⟶ X.baseChange L} {G : Subgroup (Aut (Y.baseChange L))} [Fintype G]

/-- The defining property of `pullbackAt`. -/
@[reassoc]
theorem abelJacobi_pullbackAt (h : IsQuotient π G) (y₀ : Y.Point L) :
    π ≫ 𝒥X.abelJacobi L (y₀ ≫ π) ≫ Hom.toOverHom (𝒥X.pullbackAt 𝒥Y π G y₀) =
      𝒥Y.traceAJ L G y₀ := by
  rw [pullbackAt, dite_eq_left_of_eq_true (eq_true h), IsAlbanese.fac, h.fac]

/-- **The pullback does not depend on the base point.** -/
theorem pullbackAt_eq (h : IsQuotient π G) (y₀ y₁ : Y.Point L) :
    𝒥X.pullbackAt 𝒥Y π G y₀ = 𝒥X.pullbackAt 𝒥Y π G y₁ := by
  apply (𝒥X.isAlbanese L (y₁ ≫ π)).hom_ext
  apply h.hom_ext
  rw [abelJacobi_pullbackAt 𝒥X 𝒥Y h y₁, 𝒥X.abelJacobi_translate L (y₀ ≫ π) (y₁ ≫ π),
    GrpObj.div_comp, GrpObj.comp_div, abelJacobi_pullbackAt 𝒥X 𝒥Y h y₀, traceAJ_eq 𝒥Y G y₀ y₁]
  simp only [Category.assoc, comp_toUnit_assoc, abelJacobi_pullbackAt 𝒥X 𝒥Y h y₀]

/-- **`π^* π_* = Σ_{τ ∈ G} τ_*`** on `(J_Y)_L`, in the multiplicative notation of homomorphism
groups. -/
theorem pushforwardAt_comp_pullbackAt (h : IsQuotient π G) (y₀ : Y.Point L) :
    𝒥Y.pushforwardAt 𝒥X L π y₀ ≫ 𝒥X.pullbackAt 𝒥Y π G y₀ =
      ∏ τ : G, 𝒥Y.pushforwardAt 𝒥Y L τ.val.hom y₀ := by
  apply (𝒥Y.isAlbanese L y₀).hom_ext
  rw [Hom.toOverHom_comp, abelJacobi_pushforwardAt_assoc, abelJacobi_pullbackAt 𝒥X 𝒥Y h,
    toOverHom_finsetProd, comp_prod]
  simp only [abelJacobi_pushforwardAt]
  have e (τ : G) : τ.val.hom ≫ 𝒥Y.abelJacobi L (y₀ ≫ τ.val.hom) =
      τ.val.hom ≫ 𝒥Y.abelJacobi L y₀ / (toUnit _ ≫ y₀ ≫ τ.val.hom ≫ 𝒥Y.abelJacobi L y₀) := by
    rw [𝒥Y.abelJacobi_translate L y₀ (y₀ ≫ τ.val.hom), GrpObj.comp_div, comp_toUnit_assoc,
      Category.assoc]
  simp only [e]
  rw [Finset.prod_div_distrib, ← comp_prod, ← comp_prod]
  rfl

/-- `π^* π_*` is the action of `Σ_{τ ∈ G} τ` through `groupRingAction`. -/
theorem ofHom_pushforwardAt_comp_pullbackAt (h : IsQuotient π G) (y₀ : Y.Point L) :
    End.ofHom (𝒥Y.pushforwardAt 𝒥X L π y₀ ≫ 𝒥X.pullbackAt 𝒥Y π G y₀) =
      𝒥Y.groupRingAction L y₀ G (∑ τ : G, MonoidAlgebra.of ℤ G τ) := by
  rw [pushforwardAt_comp_pullbackAt 𝒥X 𝒥Y h, map_sum]
  simp only [groupRingAction_of]
  exact ofMul_prod _ _

/-- **`π_* π^* = [|G|]`** on `(J_X)_L`. -/
theorem pullbackAt_comp_pushforwardAt (h : IsQuotient π G) (y₀ : Y.Point L) :
    𝒥X.pullbackAt 𝒥Y π G y₀ ≫ 𝒥Y.pushforwardAt 𝒥X L π y₀ = 𝟙 _ ^ Fintype.card G := by
  apply (𝒥X.isAlbanese L (y₀ ≫ π)).hom_ext
  apply h.hom_ext
  set P := π ≫ 𝒥X.abelJacobi L (y₀ ≫ π) with hP
  have hO : 𝒥Y.orbitSum L G y₀ ≫ Hom.toOverHom (𝒥Y.pushforwardAt 𝒥X L π y₀) =
      P ^ Fintype.card G := by
    simp only [orbitSum, prod_comp]
    rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [Category.assoc, abelJacobi_pushforwardAt, ← Category.assoc, h.comp_eq τ.prop]
  have hP₀ : y₀ ≫ P = 1 := by
    rw [hP, ← Category.assoc, (𝒥X.isAlbanese L (y₀ ≫ π)).comp_eq_one, Hom.one_def, toUnit_unit,
      Category.id_comp]
  rw [Hom.toOverHom_comp, abelJacobi_pullbackAt_assoc 𝒥X 𝒥Y h, traceAJ, GrpObj.div_comp,
    Category.assoc, Category.assoc, hO, MonObj.comp_pow, hP₀, one_pow, MonObj.comp_one, div_one,
    toOverHom_pow, Hom.toOverHom_id, MonObj.comp_pow, Category.comp_id, MonObj.comp_pow]

end AbelJacobiSystem

end SectionConjecture.SmoothProjCurve
