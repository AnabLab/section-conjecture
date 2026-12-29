import SectionConjecture.Standard.BrauerReciprocity.Cyclotomic
import SectionConjecture.Standard.BrauerReciprocity.CyclotomicNorm
import SectionConjecture.Standard.BrauerReciprocity.UnramifiedInvariant
import Mathlib.Algebra.Category.Grp.Injective

/-!
# The local invariant of a cyclotomic character

The invariant at `p` of the class of a Dirichlet character `ψ` of prime power conductor and of
`a = p ^ d * b`, with `b` prime to `p`. If the conductor is prime to `p`, the invariant is
`d • ψ(p)`. If it is a power of `p`, the invariant is `-ψ(b)`: for `d = 1`, twist `ψ` by a
character `η` of conductor prime to `p` with `η(p) = ψ(b)`. By class field theory `p * b` is a
norm from the field cut out by the product, so the invariants of `ψ` and `η` add up to zero.

This is the explicit form of the local reciprocity law for cyclotomic extensions of `ℚ_[p]`; see
Milne, *Class Field Theory*, VII, Example 8.2 and the proof of Lemma 8.5, for its use here.
-/

noncomputable section

namespace SectionConjecture.Standard.BrauerRat.LocalInvariant

open TauCeti TauCeti.ClassFieldTheory ValuativeRel
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith.Local

local notation "T" => AddCircle (1 : ℚ)

/-- A character with values in `ℚ/ℤ` with a prescribed value at an element of a finite group. -/
theorem exists_character_apply_eq {G : Type} [CommGroup G] (q : G) (t : T)
    (ht : orderOf q • t = 0) : ∃ η : Additive G →+ T, η (.ofMul q) = t := by
  let g : Subgroup.zpowers q := ⟨q, Subgroup.mem_zpowers q⟩
  have hg (x : Subgroup.zpowers q) : x ∈ Subgroup.zpowers g := by
    obtain ⟨_, k, rfl⟩ := x
    exact ⟨k, Subtype.ext (by simp [g])⟩
  have ho : orderOf (Multiplicative.ofAdd t) ∣ orderOf g := by
    rw [orderOf_ofAdd_eq_addOrderOf, show orderOf g = orderOf q from
      Subgroup.orderOf_mk q _]
    exact addOrderOf_dvd_of_nsmul_eq_zero ht
  let f : Additive (Subgroup.zpowers q) →+ T :=
    MonoidHom.toAdditiveLeft (monoidHomOfForallMemZpowers hg ho)
  have hf : f (.ofMul g) = t := by simp [f, monoidHomOfForallMemZpowers_apply_gen]
  obtain ⟨η, hη⟩ := (Module.Baer.of_divisible (A := T)).extension_property_addMonoidHom
    (Subgroup.zpowers q).subtype.toAdditive Subtype.val_injective f
  exact ⟨η, by rw [← hf, ← hη]; rfl⟩

section Sum

variable {K : Type} [Field K]

/-- The class of a finite sum of characters. -/
theorem charClass_sum {ι : Type*} (S : Finset ι)
    (χ : ι → Additive (AbsoluteGaloisGroup K) →+ T)
    (hχ : ∀ i, IsLocallyConstant fun g ↦ χ i (.ofMul g))
    (hS : IsLocallyConstant fun g ↦ (∑ i ∈ S, χ i) (.ofMul g)) (a : Additive Kˣ) :
    charClass (∑ i ∈ S, χ i) hS a = ∑ i ∈ S, charClass (χ i) (hχ i) a := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact (charClass_congr Finset.sum_empty hS (IsLocallyConstant.const 0) a).trans
      (charClass_zero _ a)
  | insert i S hi ih =>
    have h' : IsLocallyConstant fun g ↦ (∑ i ∈ S, χ i) (.ofMul g) := by
      have h := hS.sub (hχ i)
      convert h using 2 with g
      simp [Finset.sum_insert hi]
    rw [charClass_congr (Finset.sum_insert hi) hS ((hχ i).add h'), charClass_add _ _ (hχ i) h',
      ih h', Finset.sum_insert hi]

end Sum

section Padic

variable {p : ℕ} [Fact p.Prime]

/-- The cyclotomic characters of TauCeti's and of openai/math's local Galois groups agree. -/
theorem modCyc_resQ (ι : qbar →+* Qpbar p) (j : Qpbar p ≃ₐ[ℚ_[p]] SeparableClosure ℚ_[p])
    (n : ℕ) [NeZero n] (τ : AbsoluteGaloisGroup ℚ_[p]) :
    modCyc n (resQ ι ((j.trans τ).trans j.symm)) = cyc ℚ_[p] n τ := by
  have hz := isPrimitiveRoot_tateRoot n
  rw [modCyc_eq_iff hz]
  apply ι.injective
  rw [resQ_apply, map_pow]
  change j.symm (τ (j (ι (tateRoot n)))) = _
  rw [cyc_spec (n := n) τ (by rw [← map_pow, ← map_pow, hz.pow_eq_one, map_one, map_one]),
    map_pow, AlgEquiv.symm_apply_apply]

/-- The invariant of a character of conductor prime to `p`. -/
theorem invMap_charClass_of_not_dvd {m : ℕ} [NeZero m] (η : Additive (ZMod m)ˣ →+ T)
    (q : (ZMod m)ˣ) (hq : (q : ZMod m) = p) (a : ℚ_[p]ˣ) :
    invMap ℚ_[p] (charClass (η.comp (cyc ℚ_[p] m).toAdditive) (isLocallyConstant_comp_cyc η)
      (.ofMul a)) = (a : ℚ_[p]).valuation • η (.ofMul q) := by
  rw [invMap_charClass_unramified ℚ_[p] η q (by rw [hq, Padic.natCard_residueField]),
    Padic.toAdd_normalizedValuation_eq_valuation]

/-- The invariant of a character `ψ` modulo `p ^ k` and of `p * b` is `-ψ(b)`. -/
theorem invMap_charClass_pow_mul {k : ℕ} (ψ : Additive (ZMod (p ^ k))ˣ →+ T) (x : ℚ_[p]ˣ) (b : ℤ)
    (hb : ¬(p : ℤ) ∣ b) (hx : (x : ℚ_[p]) = p * b) (u : (ZMod (p ^ k))ˣ)
    (hu : (u : ZMod (p ^ k)) = b) :
    invMap ℚ_[p] (charClass (ψ.comp (cyc ℚ_[p] (p ^ k)).toAdditive)
      (isLocallyConstant_comp_cyc ψ) (.ofMul x)) = -ψ (.ofMul u) := by
  have hp : p.Prime := Fact.out
  -- A modulus `m` prime to `p` such that the order of `p` modulo `m` kills `ψ`.
  let n := Nat.card (ZMod (p ^ k))ˣ
  have hn : 0 < n := Nat.card_pos
  let m := p ^ n - 1
  have hm1 : p ^ n = m + 1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)).symm
  have hm0 : NeZero m := ⟨(Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' hp.one_lt)).ne'⟩
  have hpm : ¬p ∣ m := fun h ↦ hp.one_lt.ne' (Nat.dvd_one.1
    ((Nat.dvd_add_right h).1 (hm1 ▸ dvd_pow_self p hn.ne')))
  let q : (ZMod m)ˣ := ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.2 hpm)
  have hq : (q : ZMod m) = p := ZMod.coe_unitOfCoprime _ _
  have hord : n ∣ orderOf q := by
    have h1 : (p : ZMod m) ^ orderOf q = 1 := by
      rw [← hq, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    have h2 : m ∣ p ^ orderOf q - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow, h1]
      simp
    have h3 := Nat.pow_sub_one_gcd_pow_sub_one p n (orderOf q)
    rw [Nat.gcd_eq_left h2] at h3
    have h4 : p ^ n = p ^ n.gcd (orderOf q) :=
      Nat.sub_one_cancel (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) h3
    rw [Nat.pow_right_injective hp.two_le h4]
    exact Nat.gcd_dvd_right _ _
  obtain ⟨η, hη⟩ := exists_character_apply_eq q (ψ (.ofMul u)) (by
    obtain ⟨c, hc⟩ := hord
    rw [hc, mul_comm, mul_nsmul', ← map_nsmul, ← ofMul_pow, pow_card_eq_one', ofMul_one, map_zero,
      smul_zero])
  let ι : qbar →+* Qpbar p := Classical.arbitrary _
  obtain ⟨M, hfin, hM, y, hy⟩ :=
    exists_norm_of_two_characters ι hpm ψ η x b hb hx u hu q hq hη.symm
  have : IsSepClosure ℚ_[p] (Qpbar p) :=
    ⟨(inferInstance : IsSepClosed (AlgebraicClosure ℚ_[p])),
      Algebra.IsAlgebraic.isSeparable_of_perfectField (K := ℚ_[p]) (L := AlgebraicClosure ℚ_[p])⟩
  let j : Qpbar p ≃ₐ[ℚ_[p]] SeparableClosure ℚ_[p] :=
    IsSepClosure.equiv ℚ_[p] (Qpbar p) (SeparableClosure ℚ_[p])
  have h₁ := isLocallyConstant_comp_cyc (K := ℚ_[p]) ψ
  have h₂ := isLocallyConstant_comp_cyc (K := ℚ_[p]) η
  have hzero := charClass_eq_zero_of_norm
    (ψ.comp (cyc ℚ_[p] (p ^ k)).toAdditive + η.comp (cyc ℚ_[p] m).toAdditive) (h₁.add h₂)
    (j.toAlgHom.comp M.val) (fun τ ↦ by
      have h := hM ((j.trans τ).trans j.symm)
      rw [modCyc_resQ, modCyc_resQ, IntermediateField.mem_fixingSubgroup_iff] at h
      refine Iff.trans ?_ h
      refine ⟨fun h z hz ↦ j.symm_apply_eq.2 (h ⟨z, hz⟩), fun h z ↦ j.symm_apply_eq.1 (h _ z.2)⟩)
    x y hy
  rw [charClass_add _ _ h₁ h₂] at hzero
  have h := congrArg (invMap ℚ_[p]) hzero
  have hv : (x : ℚ_[p]).valuation = 1 := by
    have hb0 : (b : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.2 fun h ↦ hb (h ▸ dvd_zero _)
    rw [hx, Padic.valuation_mul (Nat.cast_ne_zero.2 hp.ne_zero) hb0, Padic.valuation_p,
      Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd hb]
    rfl
  rw [map_add, map_zero, invMap_charClass_of_not_dvd η q hq, hv, one_smul, hη] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **The invariant of a character `ψ` modulo `p ^ k`** and of `p ^ d * b` is `-ψ(b)`. -/
theorem invMap_charClass_pow {k : ℕ} (ψ : Additive (ZMod (p ^ k))ˣ →+ T) (x : ℚ_[p]ˣ) (d b : ℤ)
    (hb : ¬(p : ℤ) ∣ b) (hx : (x : ℚ_[p]) = (p : ℚ_[p]) ^ d * b) (u : (ZMod (p ^ k))ˣ)
    (hu : (u : ZMod (p ^ k)) = b) :
    invMap ℚ_[p] (charClass (ψ.comp (cyc ℚ_[p] (p ^ k)).toAdditive)
      (isLocallyConstant_comp_cyc ψ) (.ofMul x)) = -ψ (.ofMul u) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hb0 : (b : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.2 fun h ↦ hb (h ▸ dvd_zero _)
  let π : ℚ_[p]ˣ := Units.mk0 p hp0
  let y : ℚ_[p]ˣ := Units.mk0 (p * b) (mul_ne_zero hp0 hb0)
  have hxy : x = y * π ^ (d - 1) := by
    apply Units.ext
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, hx]
    change _ = (p : ℚ_[p]) * b * (p : ℚ_[p]) ^ (d - 1)
    rw [zpow_sub_one₀ hp0]
    field_simp
  have h1 := invMap_charClass_pow_mul ψ y b hb rfl u hu
  have h2 := invMap_charClass_pow_mul ψ π 1
    (by exact_mod_cast hp.not_dvd_one) (by simp [π]) 1 (by simp)
  rw [hxy, ofMul_mul, ofMul_zpow, map_add, map_zsmul, map_add, map_zsmul, h1, h2, ofMul_one,
    map_zero, neg_zero, smul_zero, add_zero]

end Padic

section Rational

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
    {σ : E →ₐ[ℚ] SeparableClosure ℚ} {g : E ≃ₐ[ℚ] E}
    {hg : ∀ τ, τ ∈ Subgroup.zpowers g} (c : Expansion σ hg)

omit [FiniteDimensional ℚ E] in
variable (K : Type) [Field K] [CharZero K] in
/-- The component at `ℓ` of an expanded character, as a character of the absolute Galois group
of an arbitrary field `K` of characteristic zero. -/
def component (ℓ : Nat.Primes) : Additive (AbsoluteGaloisGroup K) →+ T :=
  (c.ψ ℓ).comp (cyc K (ℓ.val ^ c.k ℓ)).toAdditive

omit [FiniteDimensional ℚ E] in
variable (K : Type) [Field K] [CharZero K] in
theorem isLocallyConstant_component (ℓ : Nat.Primes) :
    IsLocallyConstant fun τ ↦ component c K ℓ (.ofMul τ) :=
  isLocallyConstant_comp_cyc (c.ψ ℓ)

omit [FiniteDimensional ℚ E] in
variable (K : Type) [Field K] [CharZero K] in
theorem isLocallyConstant_sum_component :
    IsLocallyConstant fun τ ↦ (∑ ℓ ∈ c.S, component c K ℓ) (.ofMul τ) :=
  Finset.sum_induction (component c K) (fun f ↦ IsLocallyConstant fun τ ↦ f (.ofMul τ))
    (fun _ _ h h' ↦ h.add h') (IsLocallyConstant.const 0)
    fun ℓ _ ↦ isLocallyConstant_component c K ℓ

/-- The class of `a` over `ℚ_[p]` attached to the component at `ℓ` of an expanded character. -/
def localTerm (p ℓ : Nat.Primes) (a : ℚˣ) : T :=
  invMap ℚ_[p.val] (charClass (component c ℚ_[p.val] ℓ)
    (isLocallyConstant_component c ℚ_[p.val] ℓ)
    (.ofMul (Units.map (algebraMap ℚ ℚ_[p.val] : ℚ →* ℚ_[p.val]) a)))

/-- A cyclic algebra over `ℚ` is the class of the sum of the components of its character. -/
theorem cyclicBr_eq_charClass (a : ℚˣ) : cyclicBr σ hg (.ofMul a) =
    charClass (∑ ℓ ∈ c.S, component c ℚ ℓ) (isLocallyConstant_sum_component c ℚ) (.ofMul a) := by
  refine relBrInfl_cyclicClass hg σ _ (isLocallyConstant_sum_component c ℚ) (fun τ ↦ ?_) (.ofMul a)
  refine Eq.trans ?_ (c.eq_sum τ).symm
  exact AddMonoidHom.finsetSum_apply _ _ _

/-- The invariant of a cyclic algebra is the sum of those of the prime power components of its
character. -/
theorem finiteInv_cyclicBr_eq_sum (p : Nat.Primes) (a : ℚˣ) :
    finiteInv p (cyclicBr σ hg (.ofMul a)) = ∑ ℓ ∈ c.S, localTerm c p ℓ a := by
  let τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p.val] := IsSepClosed.lift
  have h (s : AbsoluteGaloisGroup ℚ_[p.val]) :
      (∑ ℓ ∈ c.S, component c ℚ_[p.val] ℓ) (.ofMul s) =
        (∑ ℓ ∈ c.S, component c ℚ ℓ) (.ofMul (absoluteGaloisGroupMap τ s)) := by
    rw [AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    exact congrArg (fun u ↦ c.ψ ℓ (.ofMul u)) (cyc_absoluteGaloisGroupMap τ s).symm
  have h2 := brBaseChange_charClass τ (∑ ℓ ∈ c.S, component c ℚ ℓ)
    (isLocallyConstant_sum_component c ℚ) (∑ ℓ ∈ c.S, component c ℚ_[p.val] ℓ)
    (isLocallyConstant_sum_component c ℚ_[p.val]) h a
  have h3 := charClass_sum c.S (component c ℚ_[p.val])
    (isLocallyConstant_component c ℚ_[p.val]) (isLocallyConstant_sum_component c ℚ_[p.val])
    (.ofMul (Units.map (algebraMap ℚ ℚ_[p.val] : ℚ →* ℚ_[p.val]) a))
  have h4 : finiteInv p (cyclicBr σ hg (.ofMul a)) =
      invMap ℚ_[p.val] (brBaseChange ℚ ℚ_[p.val] (cyclicBr σ hg (.ofMul a))) := by
    rw [finiteInv, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [h4, cyclicBr_eq_charClass c a, h2, h3, map_sum]
  simp only [localTerm]

omit [FiniteDimensional ℚ E] in
/-- The components at `ℓ ≠ p` are unramified at `p`. -/
theorem localTerm_of_ne {p ℓ : Nat.Primes} (h : p ≠ ℓ) (a : ℚˣ) :
    localTerm c p ℓ a = padicValRat p.val a • frobTerm c p ℓ := by
  refine (invMap_charClass_of_not_dvd (c.ψ ℓ) (primePart p ℓ (c.k ℓ))
    (by simp [primePart, h]) _).trans ?_
  exact congrArg (· • frobTerm c p ℓ) (Padic.valuation_ratCast (a : ℚ))

omit [FiniteDimensional ℚ E] in
/-- The component at `p` only sees the prime-to-`p` part. -/
theorem localTerm_self (p : Nat.Primes) (a : ℚˣ) (d b : ℤ) (u : (ZMod (p.val ^ c.k p))ˣ)
    (hb : ¬(p.val : ℤ) ∣ b) (hu : (u : ZMod (p.val ^ c.k p)) = b)
    (ha : (a : ℚ) = (p.val : ℚ) ^ d * b) : localTerm c p p a = -c.ψ p (.ofMul u) := by
  refine invMap_charClass_pow (c.ψ p) _ d b hb ?_ u hu
  change algebraMap ℚ ℚ_[p.val] a = _
  rw [ha, map_mul, map_zpow₀, map_natCast, map_intCast]

end Rational

end SectionConjecture.Standard.BrauerRat.LocalInvariant
