import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.InvariantMap
import SectionConjecture.Standard.BrauerReciprocity.CharacterClass
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Cyclotomic characters and the invariant of an unramified character

For a field `K` of characteristic zero, `cyc K n` is the cyclotomic character of the absolute
Galois group at level `n`. If `K` is a nonarchimedean local field with residue field of `q`
elements and `m` is prime to `q`, then the class `(η ∘ cyc K m, a)` has invariant `v(a) • η(q)`
(`invMap_charClass_unramified`), because arithmetic Frobenius acts on the `m`-th roots of unity
by `ζ ↦ ζ ^ q`. See Serre, *Local Fields*, Chapter XIV, §1.
-/

noncomputable section

namespace SectionConjecture.Standard.BrauerRat.LocalInvariant

open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology ValuativeRel

local notation "T" => AddCircle (1 : ℚ)

/-- Powers of a root of unity depend on the exponent modulo the level only. -/
theorem pow_eq_of_modEq {M : Type*} [Monoid M] {x : M} {n a b : ℕ} (hx : x ^ n = 1)
    (h : a ≡ b [MOD n]) : x ^ a = x ^ b := by
  rw [pow_eq_pow_mod a hx, pow_eq_pow_mod b hx, h]

section Cyclotomic

variable (K : Type) [Field K] [CharZero K]

local instance charZero_separableClosure : CharZero (SeparableClosure K) :=
  charZero_of_injective_algebraMap (algebraMap K _).injective

/-- The cyclotomic character of the absolute Galois group of `K` at level `n`. -/
def cyc (n : ℕ) [NeZero n] : AbsoluteGaloisGroup K →* (ZMod n)ˣ :=
  (modularCyclotomicCharacter (SeparableClosure K)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure K) n)).comp
    { toFun := fun τ ↦ τ.toRingEquiv, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }

variable {K} {n : ℕ} [NeZero n]

theorem cyc_spec (τ : AbsoluteGaloisGroup K) {ζ : SeparableClosure K} (hζ : ζ ^ n = 1) :
    τ ζ = ζ ^ (cyc K n τ : ZMod n).val :=
  modularCyclotomicCharacter.spec (SeparableClosure K)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure K) n) τ.toRingEquiv
    (rootsOfUnity.mkOfPowEq ζ hζ).2

theorem cyc_eq_iff {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ n)
    (τ : AbsoluteGaloisGroup K) (u : (ZMod n)ˣ) : cyc K n τ = u ↔ τ ζ = ζ ^ (u : ZMod n).val := by
  rw [cyc_spec τ hζ.pow_eq_one]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Units.ext (ZMod.val_injective _
    (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))⟩

variable (K n) in
theorem isLocallyConstant_cyc : IsLocallyConstant (cyc K n) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (SeparableClosure K) n
  have hint : IsIntegral K ζ := (hζ.isIntegral (NeZero.pos n)).tower_top
  have : FiniteDimensional K (IntermediateField.adjoin K {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hopen : IsOpen ((cyc K n).ker : Set (AbsoluteGaloisGroup K)) :=
    Subgroup.isOpen_mono (H₁ := (IntermediateField.adjoin K {ζ}).fixingSubgroup)
      (fun τ hτ ↦ (cyc_eq_iff hζ τ 1).2 (by
        have h1 := cyc_spec (n := n) (1 : AbsoluteGaloisGroup K) hζ.pow_eq_one
        rw [map_one] at h1
        exact ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ ζ
          (IntermediateField.mem_adjoin_simple_self K ζ)).trans h1))
      (IntermediateField.fixingSubgroup_isOpen _)
  refine (IsLocallyConstant.iff_isOpen_fiber).2 fun u ↦ ?_
  rcases (cyc K n ⁻¹' {u}).eq_empty_or_nonempty with h | ⟨σ, hσ⟩
  · rw [h]; exact isOpen_empty
  · convert hopen.preimage (continuous_const_mul σ⁻¹) using 1
    ext τ
    have hσ' : cyc K n σ = u := hσ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ← hσ', SetLike.mem_coe, MonoidHom.mem_ker,
      map_mul, map_inv, inv_mul_eq_one]
    exact eq_comm

/-- The composite of a character modulo `n` with the cyclotomic character is locally constant. -/
theorem isLocallyConstant_comp_cyc (φ : Additive (ZMod n)ˣ →+ T) :
    IsLocallyConstant fun g ↦ φ.comp (cyc K n).toAdditive (.ofMul g) :=
  (isLocallyConstant_cyc K n).comp fun u ↦ φ (.ofMul u)

/-- Cyclotomic characters are compatible with base change. -/
theorem cyc_absoluteGaloisGroupMap {L : Type} [Field L] [CharZero L] [Algebra K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) (g : AbsoluteGaloisGroup L) :
    cyc K n (absoluteGaloisGroupMap τ g) = cyc L n g := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (SeparableClosure K) n
  rw [cyc_eq_iff hζ]
  apply τ.injective
  change τ _ = τ _
  rw [absoluteGaloisGroupMap_commutes, map_pow]
  exact cyc_spec g (by rw [← map_pow, hζ.pow_eq_one, map_one])

/-- Reducing the cyclotomic character modulo a divisor of the level. -/
theorem cyc_cast {m : ℕ} [NeZero m] (h : m ∣ n) (τ : AbsoluteGaloisGroup K) :
    Units.map (ZMod.castHom h (ZMod m)).toMonoidHom (cyc K n τ) = cyc K m τ := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (SeparableClosure K) m
  symm
  rw [cyc_eq_iff hζ, cyc_spec τ (n := n) (by
    obtain ⟨c, rfl⟩ := h
    rw [pow_mul, hζ.pow_eq_one, one_pow])]
  refine pow_eq_of_modEq hζ.pow_eq_one ?_
  rw [← ZMod.natCast_eq_natCast_iff]
  change _ = (((ZMod.castHom h (ZMod m) (cyc K n τ : ZMod n)).val : ℕ) : ZMod m)
  rw [ZMod.natCast_zmod_val]
  exact (ZMod.cast_eq_val _).symm

end Cyclotomic

section Additivity

variable {K : Type} [Field K]

theorem charClass_zero (h : IsLocallyConstant fun g : AbsoluteGaloisGroup K ↦
    (0 : Additive (AbsoluteGaloisGroup K) →+ T) (.ofMul g)) (a : Additive Kˣ) :
    charClass 0 h a = 0 := by
  have := charClass_add 0 0 h h (by simpa using h) a
  rw [charClass_congr (add_zero 0) _ h] at this
  simpa using this

theorem charClass_nsmul (χ : Additive (AbsoluteGaloisGroup K) →+ T)
    (hχ : IsLocallyConstant fun g ↦ χ (.ofMul g)) (j : ℕ)
    (hj : IsLocallyConstant fun g ↦ (j • χ) (.ofMul g)) (a : Additive Kˣ) :
    charClass (j • χ) hj a = j • charClass χ hχ a := by
  induction j with
  | zero =>
    have h0 : IsLocallyConstant fun g : AbsoluteGaloisGroup K ↦
        (0 : Additive (AbsoluteGaloisGroup K) →+ T) (.ofMul g) := IsLocallyConstant.const 0
    rw [charClass_congr (zero_smul ℕ χ) hj h0, charClass_zero, zero_smul]
  | succ j ih =>
    have h' : IsLocallyConstant fun g ↦ (j • χ) (.ofMul g) := hχ.comp fun x ↦ j • x
    rw [charClass_congr (succ_nsmul χ j) hj (h'.add hχ), charClass_add _ _ h' hχ,
      ih h', succ_nsmul]

end Additivity

section Unramified

variable (K : Type) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **The invariant of an unramified character.** Let `m` be prime to the number `q` of elements
of the residue field and let `η` be a character modulo `m`. The class of `η ∘ cyc K m` and `a` has
invariant `v(a) • η(q)`. -/
theorem invMap_charClass_unramified {m : ℕ} [NeZero m] (η : Additive (ZMod m)ˣ →+ T)
    (q : (ZMod m)ˣ) (hq : (q : ZMod m) = Nat.card 𝓀[K]) (a : Kˣ) :
    invMap K (charClass (η.comp (cyc K m).toAdditive) (isLocallyConstant_comp_cyc η)
      (.ofMul a)) = (normalizedValuation K a).toAdd • η (.ofMul q) := by
  let f := orderOf q
  have hf : f ≠ 0 := (orderOf_pos q).ne'
  let E := unramifiedExtension K (SeparableClosure K) f
  let _ := finiteExtensionValuativeRel K E
  let _ := finiteExtensionNormedFieldTopology K E
  have := finiteExtension_isNonarchimedeanLocalField K E
  have := finiteExtension_valuativeExtension K E
  have : IsUnramified K E := isUnramified_unramifiedExtension hf
  have hdvd : m ∣ Nat.card 𝓀[K] ^ f - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos), Nat.cast_pow,
      ← hq, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one]
    simp
  let F := frobeniusAlgEquiv (K := K) (L := E)
  have hgen (s : Gal(E/K)) : s ∈ Subgroup.zpowers F := by
    rw [zpowers_frobeniusAlgEquiv]; exact Subgroup.mem_top s
  have hF : orderOf F = f := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, IsGalois.card_aut_eq_finrank,
      finrank_unramifiedExtension hf]
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (SeparableClosure K) m
  have hζE : ζ ∈ E := by
    obtain ⟨c, hc⟩ := hdvd
    change ζ ∈ unramifiedExtension K (SeparableClosure K) f
    rw [unramifiedExtension_eq_adjoin_setOf_pow_eq_one hf]
    refine IntermediateField.subset_adjoin _ _ (?_ : ζ ^ _ = 1)
    rw [hc, pow_mul, hζ.pow_eq_one, one_pow]
  have hunit : IsUnit (m : 𝒪[E]) := by
    have h := (isUnit_natCast_natCard_pow_sub_one K hf).map (algebraMap 𝒪[K] 𝒪[E])
    rw [map_natCast] at h
    exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hdvd) h
  have hFζ (k : ℕ) : ((F ^ k) ⟨ζ, hζE⟩ : SeparableClosure K) = ζ ^ Nat.card 𝓀[K] ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : F ⟨ζ, hζE⟩ = ⟨ζ, hζE⟩ ^ Nat.card 𝓀[K] :=
        frobeniusAlgEquiv_apply_of_pow_eq_one hunit (Subtype.ext hζ.pow_eq_one)
      rw [pow_succ, AlgEquiv.mul_apply, h1, map_pow, IntermediateField.coe_pow, ih, ← pow_mul,
        pow_succ]
  have hcyc (τ : AbsoluteGaloisGroup K) (k : ℕ) (hk : F ^ k = E.val.restrictNormalHom τ) :
      cyc K m τ = q ^ k := by
    rw [cyc_eq_iff hζ]
    have h1 : τ ζ = ((E.val.restrictNormalHom τ) ⟨ζ, hζE⟩ : SeparableClosure K) :=
      (E.val.restrictNormalHom_commutes τ ⟨ζ, hζE⟩).symm
    rw [h1, ← hk, hFζ]
    refine pow_eq_of_modEq hζ.pow_eq_one ?_
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val, hq, Nat.cast_pow]
  -- `η(q)` is a multiple of `1 / f`.
  obtain ⟨j, -, hj⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) (u := η (.ofMul q))
    (Nat.pos_of_ne_zero hf)).1 (by
      rw [← map_nsmul, ← ofMul_pow, pow_orderOf_eq_one]; exact map_zero η)
  have hj' : η (.ofMul q) = j • ((1 / f : ℚ) : T) := by
    rw [← hj, ← AddCircle.coe_nsmul]
    congr 1
    simp [div_eq_mul_inv]
  let χ₀ : Additive (AbsoluteGaloisGroup K) →+ T :=
    (genChar hgen).comp E.val.restrictNormalHom.toAdditive
  have hχ₀ : IsLocallyConstant fun g ↦ χ₀ (.ofMul g) := by
    have hr : Continuous (E.val.restrictNormalHom : AbsoluteGaloisGroup K → Gal(E/K)) := by
      rw [E.restrictNormalHom_val]
      exact InfiniteGalois.restrictNormalHom_continuous E
    exact (IsLocallyConstant.of_discrete _ |>.comp_continuous hr : IsLocallyConstant
      ((fun s : Gal(E/K) ↦ genChar hgen (.ofMul s)) ∘ _))
  have hχ : η.comp (cyc K m).toAdditive = j • χ₀ := by
    ext τ
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1
      (mem_powers_iff_mem_zpowers.2 (hgen (E.val.restrictNormalHom τ)))
    change η (.ofMul (cyc K m τ)) = j • genChar hgen (.ofMul (E.val.restrictNormalHom τ))
    rw [hcyc _ k hk, ← hk, ofMul_pow, ofMul_pow, map_nsmul, map_nsmul, genChar_generator, hF, hj',
      smul_comm]
  rw [charClass_congr hχ _ (hχ₀.comp fun x ↦ j • x), charClass_nsmul χ₀ hχ₀, map_nsmul,
    ← relBrInfl_cyclicClass hgen E.val χ₀ hχ₀ (fun _ ↦ rfl), invMap_relBrInfl,
    show cyclicClass hgen (.ofMul a) = unramifiedClass K E (.ofMul a) from rfl,
    unramifiedInv_unramifiedClass, finrank_unramifiedExtension hf, hj', smul_comm]
  congr 1
  rw [← AddCircle.coe_zsmul]
  congr 1
  simp [div_eq_mul_inv]

end Unramified

end SectionConjecture.Standard.BrauerRat.LocalInvariant
