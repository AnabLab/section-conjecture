import SectionConjecture.Standard.ClassFormation.AlphaCarry
import SectionConjecture.Standard.IdeleClassFormation.ExtInvariant
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Formation.ArtinMap
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Formation.Character

/-!
# The character formula for invariants on quotients of a class formation

Let `q : G → H` be a surjection of profinite groups, `F` a class formation on `G`, and `M` the
coefficients fixed by the kernel of `q`, with the invariant `extInv` of `ExtInvariant.lean`. Let
`U ⊆ H` be open, `V ⊴ U` open, `D` the corresponding finite layer of `G`, and `a ∈ M^U`.

For `y ∈ H¹(U, ℤ/n)` whose character `χ = y / n` vanishes on `V`, the class
`(y ∘ e) ∘ a ∈ H²(U, M)` has invariant `χ̃(rec_D a)` (`extInv_cyclicClass_comp`). Here
`rec_D : M^U → Gal(D)^ab` is TauCeti's arithmetic Artin map of the layer, and `χ̃` is the
character of `Gal(D) ≅ U/V` induced by `χ`. The proof chains four facts:

* `(y ∘ e) ∘ a` is the carry class of `(χ, a)` (`iso_cyclicClass_comp_eq_carry`);
* the carry class on `U` is inflated from the carry class on `U/V`;
* the invariant of an inflated class is the invariant of the layer (`inv_infl`);
* on the layer, the carry class is `a₀ ∪ δχ` (`artinCharacterCup_groundLevelEquiv_eq_H2π`), whose
  invariant is `χ̃(rec_D a)` by TauCeti's character formula (`character_arithmeticArtinMap`).

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, §1, the remark after Theorem 1.8;
J.-P. Serre, *Local Fields*, Chapter XI, §3, Proposition 2.
-/

noncomputable section

namespace SectionConjecture.Standard.QuotientLayer

open CategoryTheory Abelian DiscreteMod DiscreteMod.AlphaCarry TauCeti TauCeti.ContCohomology
  TauCeti.ClassFieldTheory

/-- The character of `U ⧸ V` induced by a character of `U` that vanishes on `V`. -/
def quotientChar {U : Type} [Group U] (V : Subgroup U) [V.Normal]
    (χ : Additive U →+ AddCircle (1 : ℚ)) (hχ : ∀ v ∈ V, χ (.ofMul v) = 0) :
    Additive (U ⧸ V) →+ AddCircle (1 : ℚ) :=
  MonoidHom.toAdditiveLeft (QuotientGroup.lift V (AddMonoidHom.toMultiplicativeRight χ)
    fun v hv ↦ congrArg Multiplicative.ofAdd (hχ v hv))

theorem quotientChar_mk {U : Type} [Group U] (V : Subgroup U) [V.Normal]
    (χ : Additive U →+ AddCircle (1 : ℚ)) (hχ : ∀ v ∈ V, χ (.ofMul v) = 0) (u : U) :
    quotientChar V χ hχ (.ofMul (u : U ⧸ V)) = χ (.ofMul u) := rfl

/-- The character of the abelianization of `Γ` induced by a character of `Q` and an isomorphism
`Γ ≃ Q`. -/
def abelianChar {Γ Q : Type} [Group Γ] [Group Q] (f : Γ ≃* Q)
    (χ : Additive Q →+ AddCircle (1 : ℚ)) : Additive (Abelianization Γ) →+ AddCircle (1 : ℚ) :=
  MonoidHom.toAdditiveLeft (Abelianization.lift
    ((AddMonoidHom.toMultiplicativeRight χ).comp f.toMonoidHom))

theorem abelianChar_of {Γ Q : Type} [Group Γ] [Group Q] (f : Γ ≃* Q)
    (χ : Additive Q →+ AddCircle (1 : ℚ)) (σ : Γ) :
    abelianChar f χ (.ofMul (Abelianization.of σ)) = χ (.ofMul (f σ)) := rfl

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [TotallyDisconnectedSpace H]
  {M : Type} [AddCommGroup M] [DistribMulAction H M] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul H M]

namespace FixedCoefficients

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  {q : G →ₜ* H} {F : Formation G}
  {A : Type} [AddCommGroup A] [DistribMulAction G A] [TopologicalSpace A]
  [DiscreteTopology A] [ContinuousSMul G A]
  (c : FixedCoefficients q F M) (hq : Function.Surjective q) (cf : ClassFormation F)
  (e : A ≃+ F.toRep.V) (he : ∀ (g : G) (a : A), e (g • a) = F.toRep.ρ g (e a))
  (U : Subgroup H) (hU : IsOpen (U : Set H)) (V : OpenNormalSubgroup U)

local notation "D" => layer q U hU V
local notation "P" => FixedPoints.addSubgroup V.toSubgroup M

/-- A `U`-invariant coefficient, as an invariant of the coefficient module of the layer. -/
def layerInvariant (a : M) (ha : ∀ u : U, u • a = a) : ((D).rep F).ρ.invariants :=
  ⟨c.levelEquiv U hU V hq ⟨a, fun v ↦ ha v⟩, fun σ ↦ by
    rw [← c.levelEquiv_smul hq U hU V σ]
    congr 1
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (galEquiv q U hU V hq σ)
    rw [← hu]
    exact Subtype.ext (ha u)⟩

/-- The reciprocity map at the layer `D`: a `U`-invariant coefficient `a`, read at the ground
level of `D`, followed by TauCeti's arithmetic Artin map `rec_D`. -/
def layerArtin (a : M) (ha : ∀ u : U, u • a = a) : Additive (Abelianization (D).Gal) :=
  cf.arithmeticArtinMap (D) ((D).groundLevelEquiv F (c.layerInvariant hq U hU V a ha))

variable (n : ℕ) [NeZero n]

/-- **The character formula for `extInv`.** Let `y ∈ H¹(U, ℤ/n)` have character `χ = y / n`
vanishing on `V`, and let `a ∈ M^U`. Then the invariant of `(y ∘ e) ∘ a ∈ H²(U, M)` is
`χ̃(rec_D a)`, where `χ̃` is the character of `Gal(D)^ab` induced by `χ` through
`Gal(D) ≅ U/V`. -/
theorem extInv_cyclicClass_comp [CompactSpace U]
    (y : Ext (trivialZ U) (trivialZMod U n) 1)
    (hy : ∀ v ∈ V.toSubgroup, charOf n (comparison ⟨U, hU⟩) y (.ofMul v) = 0)
    (a : M) (ha : ∀ u : U, u • a = a) :
    c.extInv cf e he U ((y.comp (cyclicClass n) (by norm_num : 1 + 1 = 2)).comp
      (Ext.mk₀ (ofHom (pointHom M a ha))) (add_zero 2)) =
      abelianChar (galEquiv q U hU V hq) (quotientChar V.toSubgroup _ hy)
        (c.layerArtin hq cf U hU V a ha) := by
  set χ := charOf n (comparison ⟨U, hU⟩) y
  have hχ := isOpen_ker_charOf n (comparison ⟨U, hU⟩) y
  set χ' := quotientChar V.toSubgroup χ hy
  have hχ' : IsOpen (χ'.ker : Set (Additive (U ⧸ V.toSubgroup))) := isOpen_discrete _
  refine (extInv_eq c cf e he U hU _).trans ?_
  have h1 := iso_cyclicClass_comp_eq_carry n (comparison ⟨U, hU⟩) M a ha y
  have h2 : H2pi U M (characterCarryCocycle χ hχ ⟨a, ha⟩) =
      explicitInfl2 U M V.toSubgroup (H2pi (U ⧸ V.toSubgroup) P
        (characterCarryCocycle χ' hχ' ⟨⟨a, fun v ↦ ha v⟩, fun σ ↦ by
          obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective σ
          exact Subtype.ext (ha u)⟩)) := by
    simp only [H2pi, QuotientAddGroup.mk'_apply]
    rw [explicitInfl2_mk]
    congr 1
  refine (congrArg (c.inv cf e U hU he) (h1.trans h2)).trans ?_
  rw [inv_infl c hq cf e he U hU V]
  have h3 : c.h2Equiv U hU V hq (H2pi (U ⧸ V.toSubgroup) P
        (characterCarryCocycle χ' hχ' ⟨⟨a, fun v ↦ ha v⟩, fun σ ↦ by
          obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective σ
          exact Subtype.ext (ha u)⟩)) =
      groupCohomology.H2π ((D).rep F) (TauCeti.groupCohomology.characterCarryCocycles₂
        ((abelianChar (galEquiv q U hU V hq) χ').comp Abelianization.of.toAdditive)
        ((D).rep F) (c.layerInvariant hq U hU V a ha)) := by
    simp only [FixedCoefficients.h2Equiv, FixedCoefficients.cohomologyIso, AddEquiv.trans_apply,
      H2pi, QuotientAddGroup.mk'_apply, explicitH2IsoGroupCohomology_mk]
    erw [groupCohomology.H2π_comp_map_apply]
    congr 1
    refine Subtype.ext (funext fun στ ↦ ?_)
    exact map_zsmul (c.levelEquiv U hU V hq) _ _
  rw [h3, ← NormalLayer.artinCharacterCup_groundLevelEquiv_eq_H2π,
    ClassFormation.character_arithmeticArtinMap]
  rfl

end FixedCoefficients

end SectionConjecture.Standard.QuotientLayer
