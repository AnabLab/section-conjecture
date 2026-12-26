import SectionConjecture.Standard.ClassFormation.Basic
import SectionConjecture.Ported.TauCeti.ContCohomology.Character
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.ComparisonDegreeTwo
import TauCeti.RepresentationTheory.Homological.ContCohomology.ConnectingMapComparison

/-!
# `α¹(G, ℤ/n)` through the carry cocycle

Let `e ∈ Ext¹_G(ℤ/n, ℤ)` be the class of `0 → ℤ → ℤ → ℤ/n → 0`. For a discrete `G`-module `C`
with `H¹(G, C) = 0`, every class in `Ext¹_G(ℤ/n, C)` is `e ∘ a` for an invariant `a ∈ C^G`, and
`e ∘ a = 0` exactly when `a ∈ n C^G` (the long exact sequence of `Ext_G(-, C)`). For
`y ∈ H¹(G, ℤ/n) = Ext¹_G(ℤ, ℤ/n)`, Milne's map is then
`α¹(e ∘ a)(y) = ι(y ∘ e ∘ a)`, and `y ∘ e ∘ a ∈ H²(G, C)` is the image of the Bockstein of `y`
under `ℤ → C`, `1 ↦ a`. Read in explicit continuous cochains, this is TauCeti's carry cocycle
`(g, h) ↦ ⌊χ'(g) + χ'(h)⌋ • a` of the character `χ = y / n : G → ℚ/ℤ`
(J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, §1, the remark after
Theorem 1.8 identifying `α¹(G, ℤ/n)` with the reciprocity map modulo `n`; J.-P. Serre, *Local
Fields*, Chapter XIV, §1, for the carry cocycle).

Main results:
* `exists_cyclicClass_comp_eq`, `cyclicClass_comp_eq_zero_iff`: `Ext¹_G(ℤ/n, C) = C^G / n`.
* `alphaMap_cyclicClass_comp`: `α¹(e ∘ a)(y) = ι((y ∘ e) ∘ a)`.
* `iso_cyclicClass_comp_eq_carry`: `(y ∘ e) ∘ a` is the carry class of `charOf n c y` and `a`.
-/

noncomputable section

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian TauCeti TauCeti.ContCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The trivial action of `G` on an abelian group, `g • v = v`. With it, `of G (ULift ℤ)` is
`trivialZ G` and `of G (ULift (ZMod n))` is `trivialZMod G n`, by definition. -/
abbrev trivialAction (V : Type u) [AddCommGroup V] : DistribMulAction G V where
  smul _ v := v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

namespace AlphaCarry

variable (n : ℕ)

/-- `ℤ/n` is discrete. -/
scoped instance instTopZMod : TopologicalSpace (ULift.{u} (ZMod n)) := ⊥

scoped instance instDiscreteZMod : DiscreteTopology (ULift.{u} (ZMod n)) := ⟨rfl⟩

/-- `G` acts trivially on `ℤ`. -/
scoped instance instActZ : DistribMulAction G (ULift.{u} ℤ) := trivialAction _

/-- `G` acts trivially on `ℤ/n`. -/
scoped instance instActZMod : DistribMulAction G (ULift.{u} (ZMod n)) := trivialAction _

scoped instance instContZ : ContinuousSMul G (ULift.{u} ℤ) := ⟨continuous_snd⟩

scoped instance instContZMod : ContinuousSMul G (ULift.{u} (ZMod n)) := ⟨continuous_snd⟩

end AlphaCarry

open AlphaCarry

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The morphism `ℤ → M`, `1 ↦ a`, for an invariant `a`. -/
def pointHom (M : Type u) [AddCommGroup M] [DistribMulAction G M] (a : M)
    (ha : ∀ g : G, g • a = a) : ULift.{u} ℤ →+[G] M where
  toFun k := k.down • a
  map_zero' := by simp
  map_add' x y := by simp [add_smul]
  map_smul' g k := by
    change k.down • a = g • (k.down • a)
    rw [smul_comm g k.down a, ha]

section Cyclic

variable (n : ℕ) [NeZero n]

/-- `0 → ℤ → ℤ → ℤ/n → 0`, multiplication by `n` and reduction modulo `n`, with the trivial
action. -/
def cyclicSES : DiscreteShortExact G (ULift.{u} ℤ) (ULift.{u} ℤ) (ULift.{u} (ZMod n)) where
  incl :=
    { toFun := fun x ↦ ⟨n * x.down⟩
      map_zero' := by ext; simp
      map_add' := fun x y ↦ by ext; simp [mul_add] }
  proj :=
    { toFun := fun x ↦ ⟨(x.down : ZMod n)⟩
      map_zero' := by ext; simp
      map_add' := fun x y ↦ by ext; simp }
  incl_equivariant _ _ := rfl
  proj_equivariant _ _ := rfl
  incl_injective x y h := by
    have h' : (n : ℤ) * x.down = n * y.down := congrArg ULift.down h
    exact ULift.ext _ _ (mul_left_cancel₀ (by exact_mod_cast NeZero.ne n) h')
  proj_surjective y := ⟨⟨(y.down.val : ℤ)⟩, ULift.ext _ _ (by
    change ((y.down.val : ℤ) : ZMod n) = y.down
    rw [Int.cast_natCast, ZMod.natCast_zmod_val])⟩
  exact y := by
    constructor
    · intro h
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y.down n).mp (congrArg ULift.down h)
      exact ⟨⟨k⟩, ULift.ext _ _ hk.symm⟩
    · rintro ⟨x, rfl⟩
      ext
      simp

/-- The class `e ∈ Ext¹_G(ℤ/n, ℤ)` of `0 → ℤ → ℤ → ℤ/n → 0`. -/
def cyclicClass : Ext (trivialZMod G n) (trivialZ G) 1 :=
  (shortExact_shortComplexOf (cyclicSES (G := G) n)).extClass

omit [IsTopologicalGroup G] in
private theorem cyclicSES_f :
    (shortComplexOf (cyclicSES (G := G) n)).f = n • 𝟙 (trivialZ G) := by
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  refine DFunLike.ext _ _ fun x ↦ ?_
  apply ULift.ext
  change (n : ℤ) * x.down = n • x.down
  simp

private theorem mk₀_f_comp {C : DiscreteMod G} {r : ℕ} (b : Ext (trivialZ G) C r) :
    (Ext.mk₀ (shortComplexOf (cyclicSES (G := G) n)).f).comp b (zero_add r) = n • b := by
  have h : (Ext.mk₀ (shortComplexOf (cyclicSES (G := G) n)).f :
      Ext (trivialZ G) (trivialZ G) 0) = n • Ext.mk₀ (𝟙 (trivialZ G)) :=
    (congrArg Ext.mk₀ (cyclicSES_f (G := G) n)).trans
      (map_nsmul Ext.addEquiv₀.symm n (𝟙 (trivialZ G)))
  have h' := congrArg (b.postcomp (trivialZ G) (zero_add r)) h
  rw [map_nsmul] at h'
  exact h'.trans (congrArg (n • ·) (Ext.mk₀_id_comp b))

/-- If `H¹(G, C) = 0`, every class of `Ext¹_G(ℤ/n, C)` is `e ∘ a` for some `a ∈ Hom_G(ℤ, C)`. -/
theorem exists_cyclicClass_comp_eq {C : DiscreteMod G}
    (h₁ : Subsingleton (Ext (trivialZ G) C 1)) (x : Ext (trivialZMod G n) C 1) :
    ∃ a : Ext (trivialZ G) C 0, (cyclicClass n).comp a (add_zero 1) = x :=
  Ext.contravariant_sequence_exact₃ (shortExact_shortComplexOf (cyclicSES (G := G) n)) C x
    (h₁.elim _ _) (add_zero 1)

/-- `e ∘ a = 0` exactly when `a` is divisible by `n` in `Hom_G(ℤ, C)`. -/
theorem cyclicClass_comp_eq_zero_iff {C : DiscreteMod G} (a : Ext (trivialZ G) C 0) :
    (cyclicClass n).comp a (add_zero 1) = 0 ↔ ∃ b : Ext (trivialZ G) C 0, n • b = a := by
  have hS := shortExact_shortComplexOf (cyclicSES (G := G) n)
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ hS C a (add_zero 1) h
    exact ⟨b, (mk₀_f_comp n b).symm.trans hb⟩
  · rintro ⟨b, rfl⟩
    let b' : Ext (shortComplexOf (cyclicSES (G := G) n)).X₂ C 0 := b
    have key : hS.extClass.comp ((Ext.mk₀ (shortComplexOf (cyclicSES (G := G) n)).f).comp b'
        (zero_add 0)) (add_zero 1) = 0 := by
      rw [← Ext.comp_assoc_of_second_deg_zero, hS.extClass_comp, Ext.zero_comp]
    exact (congrArg (fun z ↦ hS.extClass.comp z (add_zero 1)) (mk₀_f_comp n b)).symm.trans key

/-- **`α¹` on `e ∘ a`**: `α¹(e ∘ a)(y) = ι((y ∘ e) ∘ a)`, by associativity of the Yoneda product. -/
theorem alphaMap_cyclicClass_comp {C : DiscreteMod G}
    (ι : Ext (trivialZ G) C 2 →+ AddCircle (1 : ℚ)) (a : Ext (trivialZ G) C 0)
    (y : Ext (trivialZ G) (trivialZMod G n) 1) :
    alphaMap ι (trivialZMod G n) 1 (by norm_num) ((cyclicClass n).comp a (add_zero 1)) y =
      ι ((y.comp (cyclicClass n) (by norm_num : 1 + 1 = 2)).comp a (add_zero 2)) := by
  change ι (y.comp ((cyclicClass n).comp a (add_zero 1)) (by norm_num)) = _
  rw [Ext.comp_assoc_of_third_deg_zero]

end Cyclic

section Carry

variable [CompactSpace G] (n : ℕ) [NeZero n]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [NeZero n] in
private theorem htrivZMod : ∀ (g : G) (m : ULift.{u} (ZMod n)), g • m = m := fun _ _ ↦ rfl

/-- The continuous homomorphism `G → ℤ/n` that a class `y ∈ H¹(G, ℤ/n) = Ext¹_G(ℤ, ℤ/n)` is, for
the trivial action. -/
def homOf (c : ExtComparison G) (y : Ext (trivialZ G) (trivialZMod G n) 1) :
    ContinuousMonoidHom G (Multiplicative (ULift.{u} (ZMod n))) :=
  Additive.toMul (H1EquivOfSmulEqSelf (htrivZMod n)
    ((explicitH1AddEquivContinuousCohomology G (ULift.{u} (ZMod n))).symm
      (c.iso 1 (ULift.{u} (ZMod n)) y)))

/-- The character `G → ℚ/ℤ` of a class `y ∈ H¹(G, ℤ/n)`: the homomorphism `homOf c n y` followed
by `ℤ/n → ℚ/ℤ`, `1 ↦ 1/n`. -/
def charOf (c : ExtComparison G) (y : Ext (trivialZ G) (trivialZMod G n) 1) :
    Additive G →+ AddCircle (1 : ℚ) where
  toFun g := ZMod.toRatAddCircle n (Multiplicative.toAdd (homOf n c y (Additive.toMul g))).down
  map_zero' := by simp
  map_add' g h := by simp [map_mul]

omit [NeZero n] in
/-- The character of `y` has open kernel. -/
theorem isOpen_ker_charOf (c : ExtComparison G) (y : Ext (trivialZ G) (trivialZMod G n) 1) :
    IsOpen ((charOf n c y).ker : Set (Additive G)) :=
  (isOpen_discrete {m : Multiplicative (ULift.{u} (ZMod n)) |
    ZMod.toRatAddCircle n (Multiplicative.toAdd m).down = 0}).preimage
    ((homOf n c y).continuous.comp continuous_toMul)

set_option maxHeartbeats 400000 in
/-- **The Yoneda class `(y ∘ e) ∘ a` is the carry class.** Read in explicit continuous cochains,
`(y ∘ e) ∘ a ∈ H²(G, M)` is the class of `(g, h) ↦ ⌊χ'(g) + χ'(h)⌋ • a`, where `χ = charOf n c y`
and `χ'(g) ∈ [0, 1)` represents `χ(g)`. Indeed `y ∘ e` is the Bockstein of `y`: lift `y` to
`G → ℤ` by representatives in `[0, n)`; its coboundary is `n` times the carry. -/
theorem iso_cyclicClass_comp_eq_carry (c : ExtComparison G) (M : Type u) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M]
    (a : M) (ha : ∀ g : G, g • a = a) (y : Ext (trivialZ G) (trivialZMod G n) 1) :
    (explicitH2AddEquivContinuousCohomology G M).symm (c.iso 2 M
      ((y.comp (cyclicClass n) (by norm_num : 1 + 1 = 2)).comp
        (Ext.mk₀ (ofHom (pointHom M a ha))) (add_zero 2))) =
      H2pi G M (characterCarryCocycle (charOf n c y) (isOpen_ker_charOf n c y) ⟨a, ha⟩) := by
  set S := cyclicSES (G := G) n
  set χ := charOf n c y
  set hχ := isOpen_ker_charOf n c y
  set w := (explicitH1AddEquivContinuousCohomology G (ULift.{u} (ZMod n))).symm
    (c.iso 1 (ULift.{u} (ZMod n)) y) with hw_def
  set z : Z1 G (ULift.{u} (ZMod n)) :=
    (Z1EquivOfSmulEqSelf (htrivZMod n)).symm (H1EquivOfSmulEqSelf (htrivZMod n) w)
  have hw : w = (z : H1 G (ULift.{u} (ZMod n))) := by
    rw [← H1EquivOfSmulEqSelf_symm_apply, AddEquiv.symm_apply_apply]
  let one : H0 G (ULift.{u} ℤ) := ⟨1, fun _ ↦ rfl⟩
  set Z := characterCarryCocycle χ hχ one
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hrep (x : G) : (AddCircle.equivIco 1 0 (χ (Additive.ofMul x)) : ℚ) =
      (((z : G → ULift.{u} (ZMod n)) x).down.val : ℚ) / n := by
    have h0 : χ (Additive.ofMul x) =
        (((((z : G → ULift.{u} (ZMod n)) x).down.val : ℚ) / n : ℚ) : AddCircle (1 : ℚ)) :=
      ZMod.toRatAddCircle_apply n _
    have hx : (((z : G → ULift.{u} (ZMod n)) x).down.val : ℚ) / n ∈ Set.Ico (0 : ℚ) (0 + 1) := by
      refine ⟨by positivity, ?_⟩
      rw [zero_add, div_lt_one (by positivity)]
      exact_mod_cast ZMod.val_lt _
    rw [h0, AddCircle.equivIco_coe_eq hx]
  have hδ : S.explicitDelta1 w = H2pi G (ULift.{u} ℤ) Z := by
    rw [hw]
    refine S.explicitDelta1_apply z
      (e := fun g ↦ ⟨(((z : G → ULift.{u} (ZMod n)) g).down.val : ℤ)⟩)
      ((continuous_of_discreteTopology (f := fun m : ULift.{u} (ZMod n) ↦
        (⟨(m.down.val : ℤ)⟩ : ULift.{u} ℤ))).comp (mem_Z1_iff.1 z.2).1) (fun g ↦ ?_) Z.2
      (fun g h ↦ ?_)
    · apply ULift.ext
      change ((((z : G → ULift.{u} (ZMod n)) g).down.val : ℤ) : ZMod n) = _
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    · apply ULift.ext
      have hq := intCast_characterCarry χ g h
      rw [hrep, hrep, hrep] at hq
      have hq' : (n : ℚ) * characterCarry χ g h =
          (((z : G → ULift.{u} (ZMod n)) h).down.val : ℚ) -
            (((z : G → ULift.{u} (ZMod n)) (g * h)).down.val : ℚ) +
              (((z : G → ULift.{u} (ZMod n)) g).down.val : ℚ) := by
        rw [hq]
        field_simp
        ring
      change (n : ℤ) * (characterCarry χ g h • (1 : ℤ)) =
        (((z : G → ULift.{u} (ZMod n)) h).down.val : ℤ) -
          (((z : G → ULift.{u} (ZMod n)) (g * h)).down.val : ℤ) +
            (((z : G → ULift.{u} (ZMod n)) g).down.val : ℤ)
      rw [smul_eq_mul, mul_one]
      exact_mod_cast hq'
  have hcoe : explicitCoeff2 G (ULift.{u} ℤ) (pointHom M a ha) continuous_of_discreteTopology
      (H2pi G (ULift.{u} ℤ) Z) = H2pi G M (characterCarryCocycle χ hχ ⟨a, ha⟩) := by
    change explicitCoeff2 G (ULift.{u} ℤ) (pointHom M a ha) continuous_of_discreteTopology
      (Z : H2 G (ULift.{u} ℤ)) = _
    rw [explicitCoeff2_mk]
    change _ = ((characterCarryCocycle χ hχ ⟨a, ha⟩ : Z2 G M) : H2 G M)
    congr 1
    apply Subtype.ext
    funext ⟨g, h⟩
    change (characterCarry χ g h • (1 : ULift.{u} ℤ)).down • a = characterCarry χ g h • a
    simp
  have h1 := c.iso_comp_mk₀ (ULift.{u} ℤ) M (pointHom M a ha) 2
    (y.comp (cyclicClass n) (by norm_num))
  have h2 := c.iso_comp_extClass (ULift.{u} ℤ) (ULift.{u} ℤ) (ULift.{u} (ZMod n)) S 1 y
  have h3 := S.explicitIso_delta1 ((discreteH1Equiv G (ULift.{u} (ZMod n))).symm w)
  have h4 := explicitIso_coeffMap2 (G := G) (ULift.{u} ℤ) M (pointHom M a ha)
    ((discreteH2Equiv G (ULift.{u} ℤ)).symm (H2pi G (ULift.{u} ℤ) Z))
  rw [AddEquiv.symm_apply_eq]
  refine h1.trans ?_
  refine (congrArg _ h2).trans ?_
  have hy : c.iso 1 (ULift.{u} (ZMod n)) y = (explicitH1IsoContinuousCohomology G
      (ULift.{u} (ZMod n))).hom ((discreteH1Equiv G (ULift.{u} (ZMod n))).symm w) := by
    rw [explicitH1IsoContinuousCohomology_hom_apply, AddEquiv.apply_symm_apply, hw_def,
      AddEquiv.apply_symm_apply]
  rw [hy]
  refine (congrArg _ h3).trans ?_
  rw [AddEquiv.apply_symm_apply, hδ]
  refine h4.trans ?_
  rw [AddEquiv.apply_symm_apply, hcoe]
  rfl

end Carry

end SectionConjecture.Standard.DiscreteMod
