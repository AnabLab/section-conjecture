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

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul H M] in
theorem layerInvariant_zero (h : ∀ u : U, u • (0 : M) = 0) :
    c.layerInvariant hq U hU V 0 h = 0 :=
  Subtype.ext (map_zero (c.levelEquiv U hU V hq))

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul H M] in
theorem layerInvariant_add (a b : M) (ha : ∀ u : U, u • a = a) (hb : ∀ u : U, u • b = b)
    (hab : ∀ u : U, u • (a + b) = a + b) :
    c.layerInvariant hq U hU V (a + b) hab =
      c.layerInvariant hq U hU V a ha + c.layerInvariant hq U hU V b hb :=
  Subtype.ext (map_add (c.levelEquiv U hU V hq) (⟨a, fun v ↦ ha v⟩ : P) ⟨b, fun v ↦ hb v⟩ :)

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul H M] in
/-- The invariants `M^U` read at the ground level of the layer `D`, as an additive map. -/
def layerGround : FixedPoints.addSubgroup U M →+ F.level (D).ground where
  toFun a := (D).groundLevelEquiv F (c.layerInvariant hq U hU V a a.2)
  map_zero' := (congrArg ((D).groundLevelEquiv F) (c.layerInvariant_zero hq U hU V _)).trans
    (map_zero _)
  map_add' a b := (congrArg ((D).groundLevelEquiv F)
    (c.layerInvariant_add hq U hU V a b a.2 b.2 _)).trans (map_add _ _ _)

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul H M] in
/-- At the ground level, an invariant `a ∈ M^U` is `a` itself, read in the coefficients. -/
theorem layerGround_val (a : FixedPoints.addSubgroup U M) :
    (c.layerGround hq U hU V a).val = c.incl a := rfl

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul H M] in
theorem layerGround_sub_nsmul_val (a b : FixedPoints.addSubgroup U M) (n : ℕ) :
    (c.layerGround hq U hU V a - n • c.layerGround hq U hU V b).val = c.incl (a - n • b) := by
  rw [← map_nsmul, ← map_sub]
  rfl

/-- `layerArtin` as an additive map on the invariants `M^U`. -/
def layerArtinHom : FixedPoints.addSubgroup U M →+ Additive (Abelianization (D).Gal) where
  toFun a := c.layerArtin hq cf U hU V a a.2
  map_zero' := by
    refine (congrArg (fun x ↦ cf.arithmeticArtinMap (D) ((D).groundLevelEquiv F x))
      (c.layerInvariant_zero hq U hU V _)).trans ?_
    rw [map_zero, map_zero]
  map_add' a b := by
    refine (congrArg (fun x ↦ cf.arithmeticArtinMap (D) ((D).groundLevelEquiv F x))
      (c.layerInvariant_add hq U hU V a b a.2 b.2 _)).trans ?_
    rw [map_add, map_add]
    rfl

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul H M] in
theorem layerArtinHom_apply (a : FixedPoints.addSubgroup U M) :
    c.layerArtinHom hq cf U hU V a = c.layerArtin hq cf U hU V a a.2 := rfl

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul H M] in
/-- Every element of the ground level of the layer comes from an invariant of `M^U`. -/
theorem exists_groundLevelEquiv_eq (x : F.level (D).ground) :
    ∃ a : FixedPoints.addSubgroup U M,
      (D).groundLevelEquiv F (c.layerInvariant hq U hU V a a.2) = x := by
  have hx := F.mem_level.mp x.2
  obtain ⟨m, hm⟩ := c.of_fixed x.val fun g hg ↦ hx g (show q g ∈ U by rw [hg]; exact U.one_mem)
  have hfix : ∀ u : U, u • m = m := by
    intro u
    obtain ⟨g, hg⟩ := hq u.val
    apply c.injective
    have hu : u • m = q g • m := by rw [hg]; rfl
    rw [hu, c.smul, hm]
    exact hx g (show q g ∈ U by rw [hg]; exact u.2)
  exact ⟨⟨m, hfix⟩, Subtype.ext hm⟩

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul H M] in
/-- Every element of the ground level of the layer is the image of an invariant of `M^U`. -/
theorem layerGround_surjective : Function.Surjective (c.layerGround hq U hU V) :=
  c.exists_groundLevelEquiv_eq hq U hU V

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul H M] in
/-- The reciprocity map `M^U → Gal(D)^ab` is surjective. -/
theorem layerArtinHom_surjective : Function.Surjective (c.layerArtinHom hq cf U hU V) := by
  intro σ
  obtain ⟨x, rfl⟩ := cf.surjective_arithmeticArtinMap (D) σ
  obtain ⟨a, ha⟩ := c.exists_groundLevelEquiv_eq hq U hU V x
  exact ⟨a, congrArg (cf.arithmeticArtinMap (D)) ha⟩

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul H M] in
/-- The kernel of the reciprocity map is the norm subgroup of the layer. -/
theorem layerArtinHom_eq_zero_iff (a : FixedPoints.addSubgroup U M) :
    c.layerArtinHom hq cf U hU V a = 0 ↔ c.layerGround hq U hU V a ∈ (D).normSubgroup F :=
  cf.arithmeticArtinMap_eq_zero_iff (D) _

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
