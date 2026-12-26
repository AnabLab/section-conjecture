import Mathlib.FieldTheory.Galois.Infinite
import SectionConjecture.Ported.TauCeti.Algebra.CyclicCocycle
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.BrBaseChange

/-!
# The Brauer class of a character and an element

Let `χ : G_K → ℚ/ℤ` be a locally constant character of the absolute Galois group of a field `K`
and let `a ∈ Kˣ`. The powers of `a` by the carries of `χ` form a continuous `2`-cocycle, whose
class in `Br K` is `charClass χ hχ a`: the cup product of `a` and the image of `χ` in
`H²(G_K, ℤ)`. It is additive in `a` and in `χ`, it is compatible with base change, and it is the
inflated cyclic class if `χ` factors through a cyclic extension of `K`.
-/

noncomputable section

namespace SectionConjecture.Standard.BrauerRat.LocalInvariant

open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology

local notation "T" => AddCircle (1 : ℚ)

section Carry

variable {G : Type*} [Group G]

/-- The carry of a character is locally constant if the character is. -/
theorem isLocallyConstant_characterCarry [TopologicalSpace G] [IsTopologicalGroup G]
    {χ : Additive G →+ T} (hχ : IsLocallyConstant fun g ↦ χ (.ofMul g)) :
    IsLocallyConstant fun p : G × G ↦ characterCarry χ p.1 p.2 :=
  ((hχ.comp_continuous continuous_fst).prodMk (hχ.comp_continuous continuous_snd)).comp
    fun x : T × T ↦ ⌊(AddCircle.equivIco 1 0 x.1 : ℚ) + AddCircle.equivIco 1 0 x.2⌋

/-- The carries of a pulled back character are the pulled back carries. -/
theorem characterCarry_comp {H : Type*} [Group H] (χ : Additive G →+ T) (f : H →* G) (g h : H) :
    characterCarry (χ.comp f.toAdditive) g h = characterCarry χ (f g) (f h) := rfl

end Carry

variable {K : Type} [Field K]

variable (K) in
/-- A unit of `K` as a coefficient fixed by the absolute Galois group. -/
def baseUnit : Additive Kˣ →+ UnitsCoeff K :=
  (Units.map (algebraMap K (SeparableClosure K) : K →* SeparableClosure K)).toAdditive

theorem smul_baseUnit (g : AbsoluteGaloisGroup K) (a : Additive Kˣ) :
    g • baseUnit K a = baseUnit K a := by
  refine Additive.toMul.injective (Units.ext ?_)
  exact AlgEquiv.commutes g _

/-- The continuous `2`-cocycle of a locally constant character and an element of `Kˣ`. -/
def carryZ2 (χ : Additive (AbsoluteGaloisGroup K) →+ T)
    (hχ : IsLocallyConstant fun g ↦ χ (.ofMul g)) :
    Additive Kˣ →+ Z2 (AbsoluteGaloisGroup K) (UnitsCoeff K) where
  toFun a := ⟨fun p ↦ characterCarry χ p.1 p.2 • baseUnit K a, mem_Z2_iff.2
    ⟨((isLocallyConstant_characterCarry hχ).comp fun n ↦ n • baseUnit K a).continuous,
      fun g h j ↦ by
        have hs (n : ℤ) : g • (n • baseUnit K a) = n • baseUnit K a :=
          (map_zsmul (DistribSMul.toAddMonoidHom (UnitsCoeff K) g) n _).trans
            (congrArg (n • ·) (smul_baseUnit g a))
        simp only [hs]
        rw [← add_zsmul, ← add_zsmul, characterCarry_mul_add]⟩⟩
  map_zero' := Subtype.ext (funext fun p ↦ by simp)
  map_add' a b := Subtype.ext (funext fun p ↦ (congrArg _ (map_add (baseUnit K) a b)).trans
    (zsmul_add _ _ _))

theorem carryZ2_apply (χ : Additive (AbsoluteGaloisGroup K) →+ T)
    (hχ : IsLocallyConstant fun g ↦ χ (.ofMul g)) (a : Additive Kˣ)
    (g h : AbsoluteGaloisGroup K) :
    (carryZ2 χ hχ a).1 (g, h) = characterCarry χ g h • baseUnit K a := rfl

/-- **The Brauer class `(χ, a)`** of a locally constant character `χ` of the absolute Galois group
of `K` and of `a ∈ Kˣ`. -/
def charClass (χ : Additive (AbsoluteGaloisGroup K) →+ T)
    (hχ : IsLocallyConstant fun g ↦ χ (.ofMul g)) : Additive Kˣ →+ Br K :=
  (unitsRepH2Equiv K : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K) →+ Br K).comp
    ((QuotientAddGroup.mk' _).comp (carryZ2 χ hχ))

theorem charClass_apply (χ : Additive (AbsoluteGaloisGroup K) →+ T)
    (hχ : IsLocallyConstant fun g ↦ χ (.ofMul g)) (a : Additive Kˣ) :
    charClass χ hχ a = unitsRepH2Equiv K (carryZ2 χ hχ a : H2 _ _) := rfl

theorem charClass_congr {χ χ' : Additive (AbsoluteGaloisGroup K) →+ T} (h : χ = χ')
    (hχ : IsLocallyConstant fun g ↦ χ (.ofMul g)) (hχ' : IsLocallyConstant fun g ↦ χ' (.ofMul g))
    (a : Additive Kˣ) : charClass χ hχ a = charClass χ' hχ' a := by
  subst h; rfl

/-- The class `(χ, a)` is additive in `χ`: the representatives in `[0, 1)` of the values of
`χ₁ + χ₂` differ from the sums of those of `χ₁` and `χ₂` by integers. -/
theorem charClass_add (χ₁ χ₂ : Additive (AbsoluteGaloisGroup K) →+ T)
    (h₁ : IsLocallyConstant fun g ↦ χ₁ (.ofMul g)) (h₂ : IsLocallyConstant fun g ↦ χ₂ (.ofMul g))
    (h : IsLocallyConstant fun g ↦ (χ₁ + χ₂) (.ofMul g)) (a : Additive Kˣ) :
    charClass (χ₁ + χ₂) h a = charClass χ₁ h₁ a + charClass χ₂ h₂ a := by
  let n (g : AbsoluteGaloisGroup K) : ℤ :=
    ⌊(AddCircle.equivIco 1 0 (χ₁ (.ofMul g)) : ℚ) + AddCircle.equivIco 1 0 (χ₂ (.ofMul g))⌋
  have hn : IsLocallyConstant n := (h₁.prodMk h₂).comp
    fun x : T × T ↦ ⌊(AddCircle.equivIco 1 0 x.1 : ℚ) + AddCircle.equivIco 1 0 x.2⌋
  have key (g k : AbsoluteGaloisGroup K) :
      -n k - -n (g * k) + -n g = characterCarry (χ₁ + χ₂) g k -
        (characterCarry χ₁ g k + characterCarry χ₂ g k) := by
    have e (x : AbsoluteGaloisGroup K) := AddCircle.intCast_floor_equivIco_add
      (χ₁ (.ofMul x)) (χ₂ (.ofMul x))
    have e₁ := e g
    have e₂ := e k
    have e₃ := e (g * k)
    have c := intCast_characterCarry (χ₁ + χ₂) g k
    have c₁ := intCast_characterCarry χ₁ g k
    have c₂ := intCast_characterCarry χ₂ g k
    simp only [AddMonoidHom.add_apply] at c
    apply Int.cast_injective (α := ℚ)
    push_cast
    simp only [n]
    linarith
  rw [charClass_apply, charClass_apply, charClass_apply, ← map_add]
  refine congrArg _ (Eq.trans ?_ (QuotientAddGroup.mk_add _ _ _))
  refine H2pi_eq_iff.2 (mem_B2_iff'.2 ⟨fun g ↦ (-n g) • baseUnit K a,
    (hn.comp fun m ↦ (-m) • baseUnit K a).continuous, fun g k ↦ ?_⟩)
  have hs (m : ℤ) : g • (m • baseUnit K a) = m • baseUnit K a :=
    (map_zsmul (DistribSMul.toAddMonoidHom (UnitsCoeff K) g) m _).trans
      (congrArg (m • ·) (smul_baseUnit g a))
  change g • ((-n k) • baseUnit K a) - (-n (g * k)) • baseUnit K a + (-n g) • baseUnit K a =
    characterCarry (χ₁ + χ₂) g k • baseUnit K a -
      (characterCarry χ₁ g k • baseUnit K a + characterCarry χ₂ g k • baseUnit K a)
  rw [hs]
  have hk := congrArg (· • baseUnit K a) (key g k)
  simp only [add_zsmul, sub_zsmul] at hk
  exact hk

/-- The class `(χ, a)` is compatible with base change. -/
theorem brBaseChange_charClass {L : Type} [Field L] [Algebra K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    (χ : Additive (AbsoluteGaloisGroup K) →+ T) (hχ : IsLocallyConstant fun g ↦ χ (.ofMul g))
    (χ' : Additive (AbsoluteGaloisGroup L) →+ T) (hχ' : IsLocallyConstant fun g ↦ χ' (.ofMul g))
    (h : ∀ g, χ' (.ofMul g) = χ (.ofMul (absoluteGaloisGroupMap τ g))) (a : Kˣ) :
    brBaseChange K L (charClass χ hχ (.ofMul a)) =
      charClass χ' hχ' (.ofMul (Units.map (algebraMap K L : K →* L) a)) := by
  rw [charClass_apply, charClass_apply, brBaseChange_apply K L τ, AddEquiv.symm_apply_apply,
    explicitMap2_mk]
  congr 2
  refine Subtype.ext (funext fun p ↦ ?_)
  obtain ⟨g, k⟩ := p
  refine (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g k).trans ?_
  rw [carryZ2_apply, carryZ2_apply, map_zsmul]
  have hc : characterCarry χ' g k =
      characterCarry χ (absoluteGaloisGroupMap τ g) (absoluteGaloisGroupMap τ k) := by
    simp only [characterCarry, h]
  rw [hc]
  congr 1
  refine Additive.toMul.injective (Units.ext ?_)
  exact (τ.commutes _).trans (IsScalarTower.algebraMap_apply K L (SeparableClosure L) _)

section Cyclic

variable {L : Type} [Field L] [Algebra K L] {g : L ≃ₐ[K] L}
  (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

/-- The character of a cyclic Galois group sending the generator `g` to `1 / orderOf g`. -/
def genChar : Additive (L ≃ₐ[K] L) →+ T :=
  MonoidHom.toAdditiveLeft (monoidHomOfForallMemZpowers hg
    (g' := .ofAdd ((1 / orderOf g : ℚ) : T)) (by
      rcases (orderOf g).eq_zero_or_pos with h | h
      · simp [h]
      · rw [orderOf_ofAdd_eq_addOrderOf, AddCircle.addOrderOf_period_div h]))

theorem genChar_generator : genChar hg (.ofMul g) = ((1 / orderOf g : ℚ) : T) := by
  simp [genChar, monoidHomOfForallMemZpowers_apply_gen]

/-- The inflated cyclic class is the class of the inflated character. -/
theorem relBrInfl_cyclicClass [FiniteDimensional K L] [Normal K L]
    (σ : L →ₐ[K] SeparableClosure K) (χ : Additive (AbsoluteGaloisGroup K) →+ T)
    (hχ : IsLocallyConstant fun g ↦ χ (.ofMul g))
    (h : ∀ τ, χ (.ofMul τ) = genChar hg (.ofMul (σ.restrictNormalHom τ))) (a : Additive Kˣ) :
    relBrInfl K L σ (cyclicClass hg a) = charClass χ hχ a := by
  rw [← ofMul_toMul a, ← H2π_cyclicCocycle hg, relBrInfl_H2π, charClass_apply]
  congr 2
  refine Subtype.ext (funext fun p ↦ ?_)
  obtain ⟨s, t⟩ := p
  refine (relBrCocycle_apply K L σ _ s t).trans ?_
  refine Additive.toMul.injective (Units.ext ?_)
  simp only [embeddedUnitsEquivInvariants_apply, toMul_coe_embeddedUnitsInvariants]
  have hc : characterCarry χ s t =
      characterCarry (genChar hg) (σ.restrictNormalHom s) (σ.restrictNormalHom t) := by
    simp only [characterCarry, h]
  rw [carryZ2_apply, hc]
  refine Eq.trans (b := ((Units.map (σ : L →* SeparableClosure K)
    (Units.map (algebraMap K L : K →* L) a.toMul ^ characterCarry (genChar hg)
      (σ.restrictNormalHom s) (σ.restrictNormalHom t))) : SeparableClosure K)) rfl ?_
  rw [map_zpow, show Units.map (σ : L →* SeparableClosure K)
    (Units.map (algebraMap K L : K →* L) a.toMul) = (baseUnit K a).toMul from
      Units.ext (σ.commutes _)]
  rfl

end Cyclic

/-- **Norms split the class of a character.** Let `M/K` be a finite extension embedded in the
separable closure whose fixing subgroup is the kernel of the locally constant character `χ`. If
`a` is a norm from `M`, the class `(χ, a)` is zero. -/
theorem charClass_eq_zero_of_norm (χ : Additive (AbsoluteGaloisGroup K) →+ T)
    (hχ : IsLocallyConstant fun g ↦ χ (.ofMul g)) {M : Type} [Field M] [Algebra K M]
    [FiniteDimensional K M] (i : M →ₐ[K] SeparableClosure K)
    (hM : ∀ τ : AbsoluteGaloisGroup K, (∀ x, τ (i x) = i x) ↔ χ (.ofMul τ) = 0)
    (a : Kˣ) (y : M) (hy : Algebra.norm K y = a) : charClass χ hχ (.ofMul a) = 0 := by
  have hfix (τ : AbsoluteGaloisGroup K) :
      τ ∈ i.fieldRange.fixingSubgroup ↔ χ (.ofMul τ) = 0 := by
    rw [← hM, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x ↦ h _ ⟨x, rfl⟩, by rintro h _ ⟨x, rfl⟩; exact h x⟩
  have hnorm : i.fieldRange.fixingSubgroup.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    rw [hfix] at hn ⊢
    simp [hn]
  have hgal : IsGalois K i.fieldRange :=
    (InfiniteGalois.normal_iff_isGalois i.fieldRange).1 hnorm
  have : IsGalois K M := IsGalois.of_algEquiv i.equivFieldRange.symm
  -- The induced character of `Gal(M/K)`.
  have hsurj : Function.Surjective i.restrictNormalHom := i.restrictNormalHom_surjective
  have hker (τ : AbsoluteGaloisGroup K) : i.restrictNormalHom τ = 1 ↔ χ (.ofMul τ) = 0 := by
    rw [← hM, i.restrictNormalHom_eq_iff]
    rfl
  let f : AbsoluteGaloisGroup K →* Multiplicative T := AddMonoidHom.toMultiplicativeRight χ
  let χ' : Gal(M/K) →* Multiplicative T := MonoidHom.liftOfSurjective i.restrictNormalHom hsurj
    ⟨f, fun τ hτ ↦ (hker τ).1 hτ⟩
  have hχ' (τ : AbsoluteGaloisGroup K) : χ' (i.restrictNormalHom τ) = f τ :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ τ
  have hinj : Function.Injective χ' := by
    refine (injective_iff_map_eq_one χ').2 fun s hs ↦ ?_
    obtain ⟨τ, rfl⟩ := hsurj s
    exact (hker τ).2 ((hχ' τ).symm.trans hs)
  -- Its image has order `n = [M : K]`, so it consists of the multiples of `1 / n`.
  let n := Nat.card Gal(M/K)
  have hn : 0 < n := Nat.card_pos
  let e : T := ((1 / n : ℚ) : T)
  have he : addOrderOf e = n := AddCircle.addOrderOf_period_div hn
  have hsub (s : Gal(M/K)) : (χ' s).toAdd ∈ AddSubgroup.zmultiples e := by
    have h0 : n • (χ' s).toAdd = 0 := by
      rw [← toAdd_pow, ← map_pow, pow_card_eq_one', map_one, toAdd_one]
    obtain ⟨m, -, hm⟩ := (AddCircle.nsmul_eq_zero_iff hn).1 h0
    refine ⟨m, ?_⟩
    rw [← hm]
    change (m : ℤ) • ((1 / n : ℚ) : T) = _
    rw [← AddCircle.coe_zsmul]
    congr 1
    simp [div_eq_mul_inv]
  obtain ⟨g, hg⟩ : ∃ g, (χ' g).toAdd = e := by
    have hfin : Finite (AddSubgroup.zmultiples e) :=
      Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, he]; exact hn.ne')
    have hbij : Function.Bijective
        (fun s ↦ ⟨(χ' s).toAdd, hsub s⟩ : Gal(M/K) → AddSubgroup.zmultiples e) := by
      rw [Nat.bijective_iff_injective_and_card]
      exact ⟨fun s t h ↦ hinj (congrArg Subtype.val h), by rw [Nat.card_zmultiples, he]⟩
    obtain ⟨g, hg⟩ := hbij.2 ⟨e, AddSubgroup.mem_zmultiples e⟩
    exact ⟨g, congrArg Subtype.val hg⟩
  have hgen (s : Gal(M/K)) : s ∈ Subgroup.zpowers g := by
    obtain ⟨k, hk⟩ := hsub s
    exact ⟨k, hinj (Multiplicative.toAdd.injective (by
      rw [map_zpow, toAdd_zpow, hg]; exact hk))⟩
  have hord : orderOf g = n := orderOf_eq_card_of_forall_mem_zpowers hgen
  have hχg (s : Gal(M/K)) : genChar hgen (.ofMul s) = (χ' s).toAdd := by
    obtain ⟨k, rfl⟩ := hgen s
    change genChar hgen (.ofMul (g ^ k)) = (χ' (g ^ k)).toAdd
    rw [ofMul_zpow, map_zsmul, genChar_generator, hord, map_zpow, toAdd_zpow, hg]
  rw [← relBrInfl_cyclicClass hgen i χ hχ (fun τ ↦ by rw [hχg, hχ']; rfl),
    (cyclicClass_eq_zero_iff hgen).2, map_zero]
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact a.ne_zero (hy.symm.trans Algebra.norm_zero)
  exact mem_normGroup_iff.2 ⟨Units.mk0 y hy0, hy⟩

end SectionConjecture.Standard.BrauerRat.LocalInvariant
