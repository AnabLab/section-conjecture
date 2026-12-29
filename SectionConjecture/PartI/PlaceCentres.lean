import SectionConjecture.PartI.AbelSpecialization
import SectionConjecture.PartI.CentreAbel
import SectionConjecture.Standard.WeilPairingDeck

/-!
# Centres of places: functoriality

Let `k` be algebraically closed, `L / k` a function field of one variable and `η : Spec L → Y` a
point of a proper `k`-scheme. The centre `c_R ∈ Y(k)` of a place `R` of `L` (`placeCentre`) is the
closed point of the extension `Spec 𝒪_R → Y` of `η` (valuative criterion). This file proves:

* `AbelKummer.algHom_integers_eq`: `𝒪_R` has only one `k`-algebra map to `k`;
* `AbelKummer.specializesAt_placeCentre`: the generic value of a morphism `Y → A` to an abelian
  variety specializes at `R` to its value at `c_R`;
* `placeCentre_comp`: centres are functorial in `Y`;
* `placeCentre_restrict`: for `η` through `Spec L → Spec F`, the centre of `R` is the centre of
  `R|_F`;
* `placeCentre_deckPlace`: if `τ ∈ Gal(L/F)` acts on `η` as an automorphism `g` of `Y`, the centre
  of `τ R` is `g⁻¹(c_R)`.

They are used for the Kummer root in the cyclic cover (`SpecialKummerRoot.lean`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture.AbelKummer

variable {k L : Type} [Field k] [Field L] [Algebra k L]

/-- A place of a function field over an algebraically closed field has only one residue map:
two `k`-algebra maps `𝒪_Q → k` are equal. -/
theorem algHom_integers_eq (Q : TauCeti.Place k L) (r r' : Q.integers →ₐ[k] k) : r = r' := by
  -- a `k`-algebra map `𝒪_Q → k` kills the nonunits
  have hm (s : Q.integers →ₐ[k] k) (g : Q.integers) (hg : ¬IsUnit g) : s g = 0 := by
    by_contra h
    have hu : IsUnit (g - algebraMap k Q.integers (s g)) := by
      have hc : IsUnit (algebraMap k Q.integers (s g)) := (IsUnit.mk0 _ h).map _
      by_contra hn
      have hmem := (IsLocalRing.mem_maximalIdeal _).mpr hn
      have hg' := (IsLocalRing.mem_maximalIdeal _).mpr hg
      have := (IsLocalRing.maximalIdeal Q.integers).sub_mem hg' hmem
      rw [sub_sub_cancel] at this
      exact (IsLocalRing.mem_maximalIdeal _).mp this hc
    have := hu.map s
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self] at this
    exact not_isUnit_zero this
  ext f
  have hker : r (f - algebraMap k Q.integers (r f)) = 0 := by
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hnu : ¬IsUnit (f - algebraMap k Q.integers (r f)) := fun hu ↦ by
    have := hu.map r
    rw [hker] at this
    exact not_isUnit_zero this
  have h := hm r' _ hnu
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at h
  exact h.symm

variable [IsAlgClosed k]

/-- The generic value of a morphism to an abelian variety specializes at each place to its value
at the centre of the place (`placeCentre`). -/
theorem specializesAt_placeCentre (hL : TauCeti.IsFunctionField k L)
    {Y : Over (Spec (.of k))} [IsProper Y.hom] (η : SAV.spec k L ⟶ Y) (A : SAV.AbVar k)
    (a : Y ⟶ A.sch) (Q : TauCeti.Place k L) :
    SpecializesAt A (Additive.ofMul (η ≫ a)) Q
      (Additive.ofMul (placeCentre hL η Q ≫ a)) := by
  obtain ⟨l, hl⟩ : ∃ l, l = (exists_valuativeLift Q.integers η).choose := ⟨_, rfl⟩
  have hl' : SAV.specMap (IsScalarTower.toAlgHom k Q.integers L) ≫ l = η :=
    hl ▸ (exists_valuativeLift Q.integers η).choose_spec
  refine ⟨Additive.ofMul (l ≫ a), ?_, fun r ↦ ?_⟩
  · exact congrArg Additive.ofMul ((Category.assoc _ l a).symm.trans (congrArg (· ≫ a) hl'))
  · rw [algHom_integers_eq Q r (ConstantExtension.exists_isLocalHom_residue hL Q).choose]
    exact congrArg Additive.ofMul ((Category.assoc _ l a).symm.trans (by rw [hl]; rfl))

end SectionConjecture.AbelKummer

namespace SectionConjecture

variable {k L : Type} [Field k] [Field L] [Algebra k L]

section Restrict

variable {F : Type} [Field F] [Algebra k F] [Algebra F L] [IsScalarTower k F L]
  [Algebra.IsIntegral F L]

/-- The valuation ring of the restriction of a place lies in the valuation ring of the place. -/
theorem algebraMap_mem_integers_of_mem_restrict (R : TauCeti.Place k L) {f : F}
    (hf : f ∈ (R.restrict k F).integers) : algebraMap F L f ∈ R.integers := by
  rw [TauCeti.Place.mem_integers_iff_ord_nonneg] at hf ⊢
  rw [TauCeti.Place.ord_algebraMap_restrict k F R f]
  exact mul_nonneg (Int.natCast_nonneg _) hf

end Restrict

variable [IsAlgClosed k]

/-- The centre of a place for `η ≫ f` is the image under `f` of its centre for `η`. -/
theorem placeCentre_comp (hL : TauCeti.IsFunctionField k L) {Y Y' : Over (Spec (.of k))}
    [IsProper Y.hom] [IsProper Y'.hom] (η : SAV.spec k L ⟶ Y) (f : Y ⟶ Y')
    (Q : TauCeti.Place k L) : placeCentre hL (η ≫ f) Q = placeCentre hL η Q ≫ f := by
  have h := (exists_valuativeLift Q.integers η).choose_spec
  have h' := (exists_valuativeLift Q.integers (η ≫ f)).choose_spec
  have hu : (exists_valuativeLift Q.integers (η ≫ f)).choose =
      (exists_valuativeLift Q.integers η).choose ≫ f :=
    valuativeLift_unique Q.integers (h'.trans (by rw [← Category.assoc, h]))
  simp only [placeCentre, hu, Category.assoc]

section Restrict

variable {F : Type} [Field F] [Algebra k F] [Algebra F L] [IsScalarTower k F L]
  [Algebra.IsIntegral F L]

/-- `𝒪_{R|_F} → 𝒪_R`. -/
def restrictIntegersHom (R : TauCeti.Place k L) : (R.restrict k F).integers →ₐ[k] R.integers where
  toFun f := ⟨algebraMap F L f, algebraMap_mem_integers_of_mem_restrict R f.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' c := Subtype.ext (IsScalarTower.algebraMap_apply k F L c).symm

/-- **Centres of restricted places.** If `η_L` is `η_F` through `Spec L → Spec F`, the centre of a
place `R` of `L` for `η_L` is the centre of `R|_F` for `η_F`. -/
theorem placeCentre_restrict (hL : TauCeti.IsFunctionField k L)
    (hF : TauCeti.IsFunctionField k F) {Y : Over (Spec (.of k))} [IsProper Y.hom]
    (ηF : SAV.spec k F ⟶ Y) (R : TauCeti.Place k L) :
    placeCentre hL (SAV.specMap (IsScalarTower.toAlgHom k F L) ≫ ηF) R =
      placeCentre hF ηF (R.restrict k F) := by
  set i := restrictIntegersHom (F := F) R
  have hF' := (exists_valuativeLift (R.restrict k F).integers ηF).choose_spec
  have hL' := (exists_valuativeLift R.integers
    (SAV.specMap (IsScalarTower.toAlgHom k F L) ≫ ηF)).choose_spec
  have hc : (IsScalarTower.toAlgHom k R.integers L).comp i =
      (IsScalarTower.toAlgHom k F L).comp
        (IsScalarTower.toAlgHom k (R.restrict k F).integers F) := AlgHom.ext fun _ ↦ rfl
  have hu : (exists_valuativeLift R.integers
      (SAV.specMap (IsScalarTower.toAlgHom k F L) ≫ ηF)).choose =
      SAV.specMap i ≫ (exists_valuativeLift (R.restrict k F).integers ηF).choose := by
    refine valuativeLift_unique R.integers (hL'.trans ?_)
    rw [← Category.assoc, ← SAV.specMap_comp, hc, SAV.specMap_comp, Category.assoc, hF']
  rw [placeCentre, placeCentre, hu, ← Category.assoc, ← SAV.specMap_comp,
    AbelKummer.algHom_integers_eq _
      ((ConstantExtension.exists_isLocalHom_residue hL R).choose.comp i)]

end Restrict

variable {F : Type} [Field F] [Algebra k F] [Algebra F L] [IsScalarTower k F L]

/-- `τ : 𝒪_Q → 𝒪_{τ Q}` for an automorphism `τ` of `L/F`. -/
def deckIntegersHom (τ : Gal(L/F)) (Q : TauCeti.Place k L) :
    Q.integers →ₐ[k] (Standard.deckPlace τ Q).integers where
  toFun f := ⟨τ f, by
    rw [TauCeti.Place.mem_integers_iff_ord_nonneg]
    change 0 ≤ Q.ord (τ.symm (τ f))
    rw [AlgEquiv.symm_apply_apply]
    exact Q.mem_integers_iff_ord_nonneg.mp f.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' c := Subtype.ext ((τ.restrictScalars k).commutes c)

/-- **Centres of conjugate places.** If `τ ∈ Aut(L/F)` acts on `Y` through `g` (`Spec τ` followed
by `η` is `η` followed by `g`), the centre of `τ Q` is the centre of `Q` followed by `g⁻¹`. -/
theorem placeCentre_deckPlace (hL : TauCeti.IsFunctionField k L) {Y : Over (Spec (.of k))}
    [IsProper Y.hom] (η : SAV.spec k L ⟶ Y) (τ : Gal(L/F)) (g : Y ≅ Y)
    (hg : SAV.specMap ((τ : L →ₐ[F] L).restrictScalars k) ≫ η = η ≫ g.hom)
    (Q : TauCeti.Place k L) :
    placeCentre hL η (Standard.deckPlace τ Q) = placeCentre hL η Q ≫ g.inv := by
  set i := deckIntegersHom τ Q
  have hQ := (exists_valuativeLift Q.integers η).choose_spec
  have hτQ := (exists_valuativeLift (Standard.deckPlace τ Q).integers η).choose_spec
  have hc : (IsScalarTower.toAlgHom k (Standard.deckPlace τ Q).integers L).comp i =
      ((τ : L →ₐ[F] L).restrictScalars k).comp (IsScalarTower.toAlgHom k Q.integers L) :=
    AlgHom.ext fun _ ↦ rfl
  have hu : (exists_valuativeLift (Standard.deckPlace τ Q).integers η).choose =
      SAV.specMap i ≫ (exists_valuativeLift Q.integers η).choose ≫ g.inv := by
    refine valuativeLift_unique _ (hτQ.trans ?_)
    rw [← Category.assoc, ← SAV.specMap_comp, hc, SAV.specMap_comp, Category.assoc,
      reassoc_of% hQ, reassoc_of% hg, Iso.hom_inv_id, Category.comp_id]
  rw [placeCentre, placeCentre, hu, ← Category.assoc, ← SAV.specMap_comp, Category.assoc,
    AbelKummer.algHom_integers_eq _
      ((ConstantExtension.exists_isLocalHom_residue hL (Standard.deckPlace τ Q)).choose.comp i)]

end SectionConjecture
