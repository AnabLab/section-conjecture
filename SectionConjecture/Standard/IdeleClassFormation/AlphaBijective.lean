import SectionConjecture.Standard.ClassFormation.AlphaReciprocity
import SectionConjecture.Standard.IdeleClassFormation.CharacterFormula
import SectionConjecture.Standard.IdeleClassFormation.ContinuousVanishing
import SectionConjecture.Standard.IdeleClassFormation.FiniteCharacters
import SectionConjecture.Standard.IdeleClassFormation.NormProjection
import SectionConjecture.Standard.IdeleClassFormation.SourceFormation

/-!
# `α¹(U, ℤ/n)` is bijective for the `S`-idèle class formation

For the class formation `(G_S, C_S)` over the separable closure, with the invariant
`ideleClassesSInvariant`, this file proves that Milne's map
`α¹(U, ℤ/n) : Ext¹_U(ℤ/n, C_S) → Hom(H¹(U, ℤ/n), ℚ/ℤ)` is bijective for every open subgroup `U`
and every `n ≥ 1` (`bijective_alphaMap_one_ideleClassesSInvariant`). The proof uses one
arithmetic input as a hypothesis: norms from the layer `W` lie in `n · C_L` up to units outside
`S`.

The proof applies the criterion `bijective_alphaMap_one_of_reciprocity` with:
* `A = C^U`, the `U`-invariant idèle classes of `K_S` (this is `C_L`), mapping onto `C_S^U` by
  the projection, which is surjective since `H¹(U, ker) = 0`;
* `Q = Gal(D)^ab`, where `W ⊴ U` is the open normal subgroup cut out by all characters
  `U → ℤ/n` (Hermite–Minkowski, `exists_openNormalSubgroup_characters_galS`) and `D` is the
  corresponding finite layer;
* `r` the arithmetic Artin map of `D` (`layerArtinHom`), which is surjective;
* the character formula for `extInv` (`extInv_cyclicClass_comp`);
* the kernel condition, which is the arithmetic input.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, Lemma 4.5 and the first paragraph
of the proof of Theorem 4.6.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory Abelian DiscreteMod DiscreteMod.AlphaCarry TauCeti
  TauCeti.ContCohomology TauCeti.ClassFieldTheory QuotientLayer

section Characters

variable {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]
  (n : ℕ) (c : ExtComparison U)

/-- The class `y ∈ H¹(U, ℤ/n)` as a continuous homomorphism `U → ℤ/n`. -/
def zmodHom (y : Ext (trivialZ U) (trivialZMod U n) 1) : U →ₜ* Multiplicative (ZMod n) where
  toFun u := Multiplicative.ofAdd (Multiplicative.toAdd (homOf n c y u)).down
  map_one' := by simp
  map_mul' u v := by simp [map_mul]
  continuous_toFun := (continuous_of_discreteTopology
    (f := fun x : Multiplicative (ULift.{0} (ZMod n)) ↦
      Multiplicative.ofAdd (Multiplicative.toAdd x).down)).comp (homOf n c y).continuous

/-- The character of `y` is `zmodHom y` followed by `ℤ/n → ℚ/ℤ`. -/
theorem charOf_apply (y : Ext (trivialZ U) (trivialZMod U n) 1) (u : U) :
    charOf n c y (.ofMul u) = ZMod.toRatAddCircle n (Multiplicative.toAdd (zmodHom n c y u)) :=
  rfl

/-- A class of `H¹(U, ℤ/n)` is determined by its homomorphism `U → ℤ/n`. -/
theorem zmodHom_injective : Function.Injective (zmodHom (U := U) n c) := by
  intro y y' h
  have h' : homOf n c y = homOf n c y' := by
    ext u
    exact congrArg (fun χ : U →ₜ* Multiplicative (ZMod n) ↦ Multiplicative.toAdd (χ u)) h
  exact (c.iso 1 _).injective ((explicitH1AddEquivContinuousCohomology _ _).symm.injective
    ((H1EquivOfSmulEqSelf _).injective (Additive.toMul.injective h')))

/-- Every continuous homomorphism `U → ℤ/n` comes from a class of `H¹(U, ℤ/n)`. -/
theorem zmodHom_surjective : Function.Surjective (zmodHom (U := U) n c) := by
  intro χ
  let h : ContinuousMonoidHom U (Multiplicative (ULift.{0} (ZMod n))) :=
    { toFun := fun u ↦ Multiplicative.ofAdd ⟨Multiplicative.toAdd (χ u)⟩
      map_one' := by rw [map_one]; rfl
      map_mul' := fun u v ↦ by simp [map_mul]; rfl
      continuous_toFun := (continuous_of_discreteTopology (f := fun x : Multiplicative (ZMod n) ↦
        (Multiplicative.ofAdd (ULift.up (Multiplicative.toAdd x)) :
          Multiplicative (ULift.{0} (ZMod n))))).comp χ.continuous }
  refine ⟨(c.iso 1 _).symm ((explicitH1AddEquivContinuousCohomology _ _)
    ((H1EquivOfSmulEqSelf (fun _ _ ↦ rfl)).symm (Additive.ofMul h))), ?_⟩
  ext u
  simp [zmodHom, homOf, h]

/-- The character of `y` vanishes on a subgroup contained in the kernels of all characters
`U → ℤ/n`. -/
theorem charOf_eq_zero_of_le {W : Subgroup U}
    (hW : ∀ χ : U →ₜ* Multiplicative (ZMod n), W ≤ χ.toMonoidHom.ker)
    (y : Ext (trivialZ U) (trivialZMod U n) 1) {v : U} (hv : v ∈ W) :
    charOf n c y (.ofMul v) = 0 := by
  rw [charOf_apply, show zmodHom n c y v = 1 from hW (zmodHom n c y) hv]
  exact map_zero _

end Characters

variable (K : Type) [Field K] [NumberField K] (S : Finset ℕ)

local notation "G" => PartI.GalS K (SeparableClosure K) S
local notation "Nₛ" => PartI.ramKernel K (SeparableClosure K) S
local notation "q" => ContinuousMonoidHom.quotientMk Nₛ
local notation "M" => FixedPoints.addSubgroup Nₛ (IdeleClassCoeff K)
local notation "Cₛ" => ideleClassesS K (SeparableClosure K) S

local instance : ContinuousSMul G M :=
  continuousSMul_quotient_fixedPoints_addSubgroup Nₛ (IdeleClassCoeff K)

/-- The projection `C^U → C_S^U` on `Ext⁰`, applied to points of `C^U`. -/
def classProjectionPoint (U : Subgroup G) :
    FixedPoints.addSubgroup U M →+ Ext (trivialZ U) ((DiscreteMod.res (subgroupIncl U)).obj Cₛ) 0 :=
  (cohSubMap U (classProjection K S) 0).comp
    (pointClass M : FixedPoints.addSubgroup U M →+ Ext (trivialZ U) (DiscreteMod.of U M) 0)

/-- The projection `C^U → C_S^U` is surjective on points, since `H¹(U, E_S) = 0` for the units
`E_S` outside `S` (`subsingleton_cohSub_unitsOutsideLimit`). -/
theorem classProjectionPoint_surjective (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    Function.Surjective (classProjectionPoint K S U) := by
  intro x
  have hD := (classProjectionSequence_exact K S).map_of_exact (DiscreteMod.res (subgroupIncl U))
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ (trivialZ U) hD x rfl
    ((subsingleton_cohSub_unitsOutsideLimit K S U hU 1).elim _ _)
  have hs : Function.Surjective
      (pointClass M : FixedPoints.addSubgroup U M →+ Ext (trivialZ U) (DiscreteMod.of U M) 0) :=
    pointClass_surjective M
  obtain ⟨a, rfl⟩ := hs y
  exact ⟨a, hy⟩

section Layer

variable (U : Subgroup (PartI.GalS K (SeparableClosure K) S))
  (hU : IsOpen (U : Set (PartI.GalS K (SeparableClosure K) S))) [CompactSpace U]
  (W : OpenNormalSubgroup U)
  (n : ℕ) (hW : ∀ χ : U →ₜ* Multiplicative (ZMod n), W.toSubgroup ≤ χ.toMonoidHom.ker)

/-- The character of `Gal(D)^ab` attached to `y ∈ H¹(U, ℤ/n)`, where `D` is the layer of the open
normal subgroup `W ⊴ U`: the character `U → ℚ/ℤ` of `y` vanishes on `W`, so it is a character of
`U / W ≅ Gal(D)`. -/
def layerChar (y : Ext (trivialZ U) (trivialZMod U n) 1) :
    CharacterModule (Additive (Abelianization (layer q U hU W).Gal)) :=
  abelianChar (galEquiv q U hU W QuotientGroup.mk_surjective)
    (quotientChar W.toSubgroup (charOf n (comparison ⟨U, hU⟩) y)
      fun _ hv ↦ charOf_eq_zero_of_le n _ hW y hv)

theorem layerChar_galEquiv_symm (y : Ext (trivialZ U) (trivialZMod U n) 1) (u : U) :
    layerChar K S U hU W n hW y
        (.ofMul (Abelianization.of ((galEquiv q U hU W QuotientGroup.mk_surjective).symm u))) =
      charOf n (comparison ⟨U, hU⟩) y (.ofMul u) := by
  refine (abelianChar_of _ _ _).trans ?_
  rw [MulEquiv.apply_symm_apply]
  rfl

variable [NeZero n]

/-- Distinct classes of `H¹(U, ℤ/n)` give distinct characters of `Gal(D)^ab`. -/
theorem layerChar_injective : Function.Injective (layerChar K S U hU W n hW) := by
  intro y y' h
  refine zmodHom_injective n (comparison ⟨U, hU⟩) (ContinuousMonoidHom.ext fun u ↦ ?_)
  have := DFunLike.congr_fun h
    (.ofMul (Abelianization.of ((galEquiv q U hU W QuotientGroup.mk_surjective).symm u)))
  rw [layerChar_galEquiv_symm, layerChar_galEquiv_symm, charOf_apply, charOf_apply] at this
  exact congrArg Multiplicative.ofAdd (ZMod.toRatAddCircle_injective n this)

/-- If the characters `U → ℤ/n` separate the points of `U / W`, then the characters `layerChar y`
separate the points of `Gal(D)^ab`. -/
theorem layerChar_separates
    (hsep : ∀ u : U, (∀ χ : U →ₜ* Multiplicative (ZMod n), χ u = 1) → u ∈ W.toSubgroup)
    (σ : Additive (Abelianization (layer q U hU W).Gal))
    (hσ : ∀ y, layerChar K S U hU W n hW y σ = 0) : σ = 0 := by
  have hq : Function.Surjective q := QuotientGroup.mk_surjective
  obtain ⟨τ', rfl⟩ := Additive.ofMul.surjective σ
  have hab : Function.Surjective
      (Abelianization.of : (layer q U hU W).Gal →* Abelianization (layer q U hU W).Gal) :=
    QuotientGroup.mk_surjective
  obtain ⟨τ, rfl⟩ := hab τ'
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (galEquiv q U hU W hq τ)
  have hτ : τ = (galEquiv q U hU W hq).symm u := by rw [hu, MulEquiv.symm_apply_apply]
  subst hτ
  have huW : u ∈ W.toSubgroup := hsep u fun χ ↦ by
    obtain ⟨y, rfl⟩ := zmodHom_surjective n (comparison ⟨U, hU⟩) χ
    have h := hσ y
    rw [layerChar_galEquiv_symm, charOf_apply, ZMod.toRatAddCircle_eq_zero] at h
    exact congrArg Multiplicative.ofAdd h
  have h1 : (u : U ⧸ W.toSubgroup) = 1 := (QuotientGroup.eq_one_iff u).2 huW
  refine (congrArg (fun x ↦ Additive.ofMul (Abelianization.of ((galEquiv q U hU W hq).symm x)))
    h1).trans ?_
  refine (congrArg (fun x ↦ Additive.ofMul (Abelianization.of x)) (map_one _)).trans ?_
  exact congrArg Additive.ofMul (map_one _)

/-- **The character formula for `C_S`.** For `y ∈ H¹(U, ℤ/n)` and `a ∈ C^U`, the invariant of
`(y ∘ δ) ∘ [a] ∈ H²(U, C_S)` is the character `layerChar y` evaluated at the Artin symbol of `a`
in the layer `D`. -/
theorem ideleClassesSInvariant_cyclicClass_comp (y : Ext (trivialZ U) (trivialZMod U n) 1)
    (a : FixedPoints.addSubgroup U M) :
    ideleClassesSInvariant K S U ((y.comp (cyclicClass n) (by norm_num : 1 + 1 = 2)).comp
        (classProjectionPoint K S U a) (add_zero 2)) =
      layerChar K S U hU W n hW y ((classCoefficients K S).layerArtinHom
        QuotientGroup.mk_surjective (globalClassFormation K) U hU W a) := by
  have hassoc : (y.comp (cyclicClass n) (by norm_num : 1 + 1 = 2)).comp
      (classProjectionPoint K S U a) (add_zero 2) = cohSubMap U (classProjection K S) 2
        ((y.comp (cyclicClass n) (by norm_num : 1 + 1 = 2)).comp
          ((pointClass M :
            FixedPoints.addSubgroup U M →+ Ext (trivialZ U) (DiscreteMod.of U M) 0) a)
          (add_zero 2)) :=
    (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm
  rw [hassoc]
  refine (transportInvariant_apply (classProjection K S) (restrictedInvariant K S) U
    (bijective_cohSubMap_classProjection K S U hU 2) _).trans ?_
  have key := (classCoefficients K S).extInv_cyclicClass_comp QuotientGroup.mk_surjective
    (globalClassFormation K) (ideleClassCoeffEquivGlobalFormation K)
    (ideleClassCoeffEquivGlobalFormation_smul K) U hU W n y
    (fun _ hv ↦ charOf_eq_zero_of_le n _ hW y hv) a a.2
  exact key

end Layer

/-- A point of `C^U` represented by units away from `S` dies in `C_S`: the class projection kills
the image of `E_S` (`classProjectionSequence`). -/
theorem classProjectionPoint_eq_zero (U : Subgroup G) (x : FixedPoints.addSubgroup U M)
    (u : unitsOutsideLimit K S)
    (hx : ((x : M) : IdeleClassCoeff K) = ideleClassMk K (unitsOutsideIncl K S u)) :
    classProjectionPoint K S U x = 0 := by
  have hu : (classProjection K S).hom.hom (x : M) = 0 := by
    have h := congrArg (fun φ ↦ φ.hom.hom u) (classProjectionSequence K S).zero
    have hxu : (x : M) = (classProjectionSequence K S).f.hom.hom u := Subtype.ext hx
    rw [hxu]
    exact h
  have hφ : ofHom (pointHom M (x : M) x.2) ≫
      (DiscreteMod.res (subgroupIncl U)).map (classProjection K S) = 0 := by
    refine (smooth U).ι.map_injective (Rep.hom_ext (DFunLike.ext _ _ fun k ↦ ?_))
    change (classProjection K S).hom.hom ((k : ULift.{0} ℤ).down • (x : M)) = 0
    refine (map_zsmul (classProjection K S).hom.hom (k : ULift.{0} ℤ).down (x : M)).trans ?_
    exact (congrArg (fun z ↦ (k : ULift.{0} ℤ).down • z) hu).trans (smul_zero _)
  change (Ext.mk₀ (ofHom (pointHom M (x : M) x.2))).comp
    (Ext.mk₀ ((DiscreteMod.res (subgroupIncl U)).map (classProjection K S))) (add_zero 0) = 0
  refine (Ext.mk₀_comp_mk₀ (ofHom (pointHom M (x : M) x.2))
    ((DiscreteMod.res (subgroupIncl U)).map (classProjection K S))).trans ?_
  exact (congrArg Ext.mk₀ hφ).trans (Ext.mk₀_zero _ _)

/-- **The norm input in the form of the criterion.** If the Artin symbol of `a ∈ C^U` in the layer
of `W` is trivial, then the class of `a` in `C_S^U` is divisible by `n`. By
`exists_nsmul_sub_eq_unitsOutside_of_mem_normSubgroup`, `a - n • b` is represented by units away
from `S` for some `b ∈ C^U`, and those die in `C_S` (`classProjectionPoint_eq_zero`). -/
theorem exists_classProjectionPoint_eq_nsmul (U : Subgroup G) (hU : IsOpen (U : Set G))
    (W : OpenNormalSubgroup U) (n : ℕ) [NeZero n]
    (hW : ∀ χ : U →ₜ* Multiplicative (ZMod n), W.toSubgroup ≤ χ.toMonoidHom.ker)
    (a : FixedPoints.addSubgroup U M)
    (ha : (classCoefficients K S).layerArtinHom QuotientGroup.mk_surjective
      (globalClassFormation K) U hU W a = 0) :
    ∃ a' : FixedPoints.addSubgroup U M,
      classProjectionPoint K S U a = n • classProjectionPoint K S U a' := by
  have hq : Function.Surjective q := QuotientGroup.mk_surjective
  have hmem := ((classCoefficients K S).layerArtinHom_eq_zero_iff hq (globalClassFormation K)
    U hU W a).1 ha
  obtain ⟨b, u, hbu⟩ := exists_nsmul_sub_eq_unitsOutside_of_mem_normSubgroup K S U hU W hW _ hmem
  have hb := (classCoefficients K S).layerGround_surjective hq U hU W b
  have hb' := hb.choose_spec
  rw [← hb'] at hbu
  have h2 := ((classCoefficients K S).layerGround_sub_nsmul_val hq U hU W a hb.choose n).symm.trans
    hbu
  have hzero := classProjectionPoint_eq_zero K S U (a - n • hb.choose) u h2
  have e1 : classProjectionPoint K S U (a - n • hb.choose) =
      classProjectionPoint K S U a - n • classProjectionPoint K S U hb.choose :=
    (map_sub (classProjectionPoint K S U) a (n • hb.choose)).trans
      (congrArg (classProjectionPoint K S U a - ·)
        (map_nsmul (classProjectionPoint K S U) n hb.choose))
  exact ⟨hb.choose, sub_eq_zero.mp (e1.symm.trans hzero)⟩

/-- **`α¹(U, ℤ/n)` is bijective for `(G_S, C_S)`**, over the separable closure: for every open
subgroup `U` and every `n ≥ 1`, Milne's map `Ext¹_U(ℤ/n, C_S) → H¹(U, ℤ/n)^∨` is bijective. -/
theorem bijective_alphaMap_one_ideleClassesSInvariant
    {p : ℕ} (hpS : p ∈ S) (hp : p.Prime) (U : Subgroup G) (hU : IsOpen (U : Set G)) (n : ℕ)
    [NeZero n] :
    Function.Bijective (alphaMap (ideleClassesSInvariant K S U) (trivialZMod U n) 1
      (by norm_num)) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  have hWex :=
    exists_openNormalSubgroup_characters_galS (K := K) (Kb := SeparableClosure K) S U hU n
  exact bijective_alphaMap_one_of_reciprocity n _
    ((isPClassFormation_ideleClassesS K S hpS hp).subsingleton_one U hU)
    (classProjectionPoint K S U) (classProjectionPoint_surjective K S U hU)
    _ ((classCoefficients K S).layerArtinHom_surjective QuotientGroup.mk_surjective
      (globalClassFormation K) U hU hWex.choose)
    (layerChar K S U hU hWex.choose n hWex.choose_spec.1)
    (layerChar_injective K S U hU hWex.choose n hWex.choose_spec.1)
    (layerChar_separates K S U hU hWex.choose n hWex.choose_spec.1 hWex.choose_spec.2)
    (exists_classProjectionPoint_eq_nsmul K S U hU hWex.choose n hWex.choose_spec.1)
    (ideleClassesSInvariant_cyclicClass_comp K S U hU hWex.choose n hWex.choose_spec.1)

end SectionConjecture.Standard
