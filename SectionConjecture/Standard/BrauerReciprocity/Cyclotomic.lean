import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Real
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.InvariantMap
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.BrBaseChange

/-!
# Prime-power expansion of cyclic characters over the rationals

Milne, *Class Field Theory*, VII §§7–8. Restriction to a cyclic cyclotomic
extension factors through the character modulo an integer. The Chinese remainder
theorem then separates the prime-power terms, which determine both the action
of each local uniformizer and the action of complex conjugation.
-/

open TauCeti TauCeti.ClassFieldTheory
open scoped BigOperators

noncomputable section

namespace SectionConjecture.Standard.BrauerRat

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

local notation "T" => AddCircle (1 : ℚ)

/-- A rational prime, viewed as a unit of `ℚ`. -/
def primeUnit (p : Nat.Primes) : ℚˣ :=
  Units.mk0 p.val (by exact_mod_cast p.property.ne_zero)

/-- The unit `-1` and the rational primes generate the group of nonzero rationals. -/
theorem eq_top_of_neg_one_of_prime (H : AddSubgroup (Additive ℚˣ))
    (hm : Additive.ofMul (-1 : ℚˣ) ∈ H)
    (hp : ∀ p : Nat.Primes, Additive.ofMul (primeUnit p) ∈ H) : H = ⊤ := by
  have hNat : ∀ n : ℕ, n ≠ 0 → ∃ u : ℚˣ, (u : ℚ) = n ∧ Additive.ofMul u ∈ H := by
    refine Nat.recOnMul ?_ ?_ ?_ ?_
    · exact fun h ↦ (h rfl).elim
    · exact fun _ ↦ ⟨1, by simp, H.zero_mem⟩
    · intro p hprime _
      exact ⟨primeUnit ⟨p, hprime⟩, rfl, hp ⟨p, hprime⟩⟩
    · intro a b ha hb hab
      obtain ⟨u, hu, huH⟩ := ha (left_ne_zero_of_mul hab)
      obtain ⟨v, hv, hvH⟩ := hb (right_ne_zero_of_mul hab)
      exact ⟨u * v, by simp only [Units.val_mul, hu, hv, Nat.cast_mul], H.add_mem huH hvH⟩
  have hInt (n : ℤ) (hn : n ≠ 0) : ∃ u : ℚˣ, (u : ℚ) = n ∧ Additive.ofMul u ∈ H := by
    cases n with
    | ofNat m =>
      have hm₀ : m ≠ 0 := fun h ↦ hn (congrArg Int.ofNat h)
      simpa using hNat m hm₀
    | negSucc m =>
      obtain ⟨u, hu, huH⟩ := hNat (m + 1) (Nat.succ_ne_zero m)
      exact ⟨(-1 : ℚˣ) * u, by simp [hu, Int.negSucc_eq], H.add_mem hm huH⟩
  refine (AddSubgroup.eq_top_iff' H).2 fun x ↦ ?_
  let q : ℚ := ↑(Additive.toMul x : ℚˣ)
  obtain ⟨u, hu, huH⟩ := hInt q.num (Rat.num_ne_zero.2 (Units.ne_zero (Additive.toMul x)))
  obtain ⟨v, hv, hvH⟩ := hNat q.den q.den_ne_zero
  have he : u / v = Additive.toMul x :=
    Units.ext (by simpa only [Units.val_div_eq_div_val, hu, hv] using Rat.num_div_den q)
  change Additive.ofMul (Additive.toMul x) ∈ H
  rw [← he]
  exact H.sub_mem huH hvH

/-- The cyclotomic character of the absolute Galois group of `ℚ` at level `n`. -/
noncomputable def cycMod (n : ℕ) [NeZero n] (τ : TauCeti.AbsoluteGaloisGroup ℚ) : (ZMod n)ˣ :=
  modularCyclotomicCharacter (SeparableClosure ℚ)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure ℚ) n) τ.toRingEquiv

/-- For the rational reciprocity calculation, reducing the cyclotomic character modulo a
positive divisor gives the character at that divisor. -/
theorem cycMod_cast (m n : ℕ) [NeZero m] [NeZero n] (h : m ∣ n)
    (τ : TauCeti.AbsoluteGaloisGroup ℚ) :
    Units.map (ZMod.castHom h (ZMod m)).toMonoidHom (cycMod n τ) = cycMod m τ := by
  apply Units.ext
  apply modularCyclotomicCharacter.unique (SeparableClosure ℚ)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure ℚ) m) τ.toRingEquiv
  intro t ht
  have htPow := (mem_rootsOfUnity m t).mp ht
  have htN : t ∈ rootsOfUnity n (SeparableClosure ℚ) :=
    (mem_rootsOfUnity n t).mpr
      (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one htPow).trans h))
  let a : ZMod n := (cycMod n τ).val
  let c : ZMod m := ZMod.castHom h (ZMod m) a
  have hc : a.val ≡ c.val [MOD m] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [ZMod.natCast_zmod_val]
    exact (ZMod.cast_eq_val a).symm
  have hpow : t ^ a.val = t ^ c.val :=
    pow_eq_pow_iff_modEq.mpr (hc.of_dvd (orderOf_dvd_of_pow_eq_one htPow))
  exact (modularCyclotomicCharacter.spec (SeparableClosure ℚ)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure ℚ) n)
    τ.toRingEquiv htN).trans (congrArg (fun u : (SeparableClosure ℚ)ˣ ↦ (u : SeparableClosure ℚ)) hpow)

/-- In the rational reciprocity calculation, restriction to a Galois extension that
embeds in the `N`-th cyclotomic field factors through the character at level `N`. -/
theorem exists_cycMod_factor {E : Type} [Field E] [Algebra ℚ E] [IsGalois ℚ E]
    (σ : E →ₐ[ℚ] SeparableClosure ℚ) (N : ℕ) [NeZero N] (i : E →ₐ[ℚ] CyclotomicField N ℚ) :
    ∃ ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E), ∀ τ : TauCeti.AbsoluteGaloisGroup ℚ,
      ρ (cycMod N τ) = σ.restrictNormalHom τ := by
  let C := CyclotomicField N ℚ
  let : Algebra E C := i.toRingHom.toAlgebra
  let : IsScalarTower ℚ E C := IsScalarTower.of_algHom i
  let : Algebra.IsAlgebraic E C := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  obtain ⟨j, hj⟩ := IsSepClosed.surjective_domRestrict_of_isSeparable (E := C) E σ
  have hcomp (x : E) : j (i x) = σ x := DFunLike.congr_fun hj x
  let : NeZero (N : ℚ) := ⟨by exact_mod_cast NeZero.ne N⟩
  let : IsCyclotomicExtension {N} ℚ C := CyclotomicField.isCyclotomicExtension N ℚ
  let : IsGalois ℚ C := IsCyclotomicExtension.isGalois {N} ℚ C
  let e := IsCyclotomicExtension.Rat.galEquivZMod N C
  refine ⟨i.restrictNormalHom.comp e.symm.toMonoidHom, fun τ ↦ ?_⟩
  have he : e (j.restrictNormalHom τ) = cycMod N τ := by
    apply Units.ext
    apply ZMod.val_injective
    let ζ := IsCyclotomicExtension.zeta N ℚ C
    have hζ : IsPrimitiveRoot ζ N := IsCyclotomicExtension.zeta_spec N ℚ C
    have hjζ : IsPrimitiveRoot (j ζ) N := hζ.map_of_injective j.injective
    let t := (hjζ.isUnit (NeZero.ne N)).unit
    have ht : t ∈ rootsOfUnity N (SeparableClosure ℚ) :=
      (hjζ.isUnit_unit (NeZero.ne N)).mem_rootsOfUnity
    have htval : (t : SeparableClosure ℚ) = j ζ := IsUnit.unit_spec _
    have hc := modularCyclotomicCharacter.spec (SeparableClosure ℚ)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure ℚ) N) τ.toRingEquiv ht
    rw [htval] at hc
    have hz := congrArg j (IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq
      N C (j.restrictNormalHom τ) hζ.pow_eq_one)
    rw [j.restrictNormalHom_commutes, map_pow] at hz
    exact hjζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (hz.symm.trans hc)
  change i.restrictNormalHom (e.symm (cycMod N τ)) = σ.restrictNormalHom τ
  rw [← he, MulEquiv.symm_apply_apply]
  symm
  apply σ.restrictNormalHom_eq_iff.mpr
  intro x
  calc
    τ (σ x) = τ (j (i x)) := congrArg τ (hcomp x).symm
    _ = j (j.restrictNormalHom τ (i x)) := (j.restrictNormalHom_commutes τ (i x)).symm
    _ = j (i (i.restrictNormalHom (j.restrictNormalHom τ) x)) :=
      congrArg j (i.restrictNormalHom_commutes (j.restrictNormalHom τ) x).symm
    _ = σ (i.restrictNormalHom (j.restrictNormalHom τ) x) := hcomp _

/-- A character of the units modulo a positive integer is the sum of its prime-power components
under the Chinese remainder theorem (Milne, *Class Field Theory*, VII §8). -/
theorem exists_prime_power_characters (N : ℕ) [NeZero N]
    (χ : Additive (ZMod N)ˣ →+ AddCircle (1 : ℚ)) :
    ∃ (S : Finset Nat.Primes) (k : Nat.Primes → ℕ)
      (ψ : ∀ p : Nat.Primes, Additive (ZMod (p.val ^ k p))ˣ →+ AddCircle (1 : ℚ))
      (hd : ∀ p ∈ S, p.val ^ k p ∣ N),
      ∀ u : (ZMod N)ˣ, χ (Additive.ofMul u) = ∑ p ∈ S.attach,
        ψ p.val (Additive.ofMul
          (Units.map (ZMod.castHom (hd p.val p.property)
            (ZMod (p.val ^ k p.val))).toMonoidHom u)) := by
  classical
  let S : Finset Nat.Primes := N.primeFactors.subtype Nat.Prime
  let k : Nat.Primes → ℕ := fun p ↦ N.factorization p.val
  let a : S → ℕ := fun p ↦ p.val.val ^ k p.val
  have hprod : (∏ p : S, a p) = N := by
    calc
      (∏ p : S, a p) = ∏ p ∈ S, p.val ^ N.factorization p.val :=
        Finset.prod_coe_sort S (fun p : Nat.Primes ↦ p.val ^ N.factorization p.val)
      _ = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
        Finset.prod_subtype_of_mem (s := N.primeFactors) (p := Nat.Prime)
          (fun p ↦ p ^ N.factorization p) (fun _ ↦ Nat.prime_of_mem_primeFactors)
      _ = N := (Nat.prod_primeFactors_pow_factorization (NeZero.ne N)).symm
  have hcoprime : Pairwise (fun i j : S ↦ (a i).Coprime (a j)) := by
    intro i j hij
    exact ((Nat.coprime_primes i.val.property j.val.property).2
      (fun h ↦ hij (Subtype.ext (Subtype.ext h)))).pow _ _
  let r : ZMod N ≃+* ∀ p : S, ZMod (a p) :=
    (ZMod.ringEquivCongr hprod.symm).trans (ZMod.prodEquivPi a hcoprime)
  let e : (ZMod N)ˣ ≃* ∀ p : S, (ZMod (a p))ˣ :=
    (Units.mapEquiv r.toMulEquiv).trans MulEquiv.piUnits
  have hd : ∀ p : Nat.Primes, p ∈ S → p.val ^ k p ∣ N :=
    fun p _ ↦ (p.property.pow_dvd_iff_le_factorization (NeZero.ne N)).2 le_rfl
  have he (u : (ZMod N)ˣ) (p : S) :
      e u p = Units.map (ZMod.castHom (hd p.val p.property) (ZMod (a p))).toMonoidHom u := by
    apply Units.ext
    change r (u : ZMod N) p = ZMod.castHom (hd p.val p.property) (ZMod (a p)) u.val
    exact RingHom.congr_fun (Subsingleton.elim
      ((Pi.evalRingHom (fun q : S ↦ ZMod (a q)) p).comp r.toRingHom)
      (ZMod.castHom (hd p.val p.property) (ZMod (a p)))) u.val
  let ψ (p : Nat.Primes) : Additive (ZMod (p.val ^ k p))ˣ →+ AddCircle (1 : ℚ) :=
    if hp : p ∈ S then χ.comp
      (e.symm.toMonoidHom.comp (MonoidHom.mulSingle (fun q : S ↦ (ZMod (a q))ˣ) ⟨p, hp⟩)).toAdditive
    else 0
  refine ⟨S, k, ψ, hd, fun u ↦ ?_⟩
  rw [← Finset.sum_coe_sort_eq_attach]
  calc
    χ (Additive.ofMul u) =
        χ (Additive.ofMul (e.symm (∏ p : S, Pi.mulSingle p (e u p)))) := by
      rw [Finset.univ_prod_mulSingle, e.symm_apply_apply]
    _ = ∑ p : S, χ (Additive.ofMul (e.symm (Pi.mulSingle p (e u p)))) := by
      rw [map_prod, ofMul_prod, map_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [he u p]
      simp only [ψ, dite_eq_left p.property, AddMonoidHom.comp_apply]
      rfl

/-- The finite local invariant of a rational Brauer class. -/
def finiteInv (p : Nat.Primes) : Br ℚ →+ T :=
  (invMap ℚ_[p.val]).toAddMonoidHom.comp (brBaseChange ℚ ℚ_[p.val])

/-- The invariant at the real place. -/
def infiniteInv : Br ℚ →+ T := realInv.comp (brBaseChange ℚ ℝ)

variable {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (σ : E →ₐ[ℚ] SeparableClosure ℚ) {g : E ≃ₐ[ℚ] E} (hg : ∀ τ, τ ∈ Subgroup.zpowers g)

/-- The character dual to the generator used by `TauCeti.cyclicClass`. -/
def generatorCharacter : Additive (E ≃ₐ[ℚ] E) →+ T :=
  MonoidHom.toAdditiveLeft (monoidHomOfForallMemZpowers hg
    (g' := .ofAdd ((1 / orderOf g : ℚ) : T)) (by
      rcases (orderOf g).eq_zero_or_pos with h | h
      · simp [h]
      · rw [orderOf_ofAdd_eq_addOrderOf, AddCircle.addOrderOf_period_div h]))

/-- The rational cyclic algebra with parameter in `ℚˣ`. -/
def cyclicBr : Additive ℚˣ →+ Br ℚ :=
  (relBrInfl ℚ E σ).comp (cyclicClass hg)

/-- The decomposition of the cyclic character into prime-power characters. -/
structure Expansion where
  S : Finset Nat.Primes
  k : Nat.Primes → ℕ
  ψ : ∀ p : Nat.Primes, Additive (ZMod (p.val ^ k p))ˣ →+ T
  eq_sum : ∀ τ : AbsoluteGaloisGroup ℚ,
    generatorCharacter hg (.ofMul (σ.restrictNormalHom τ)) =
      ∑ p ∈ S, ψ p (.ofMul (cycMod (p.val ^ k p) τ))

omit [FiniteDimensional ℚ E] in
/-- A cyclic character factoring through the level `N` cyclotomic character has a
prime-power expansion. -/
theorem exists_expansion (N : ℕ) [NeZero N] (ρ : (ZMod N)ˣ →* (E ≃ₐ[ℚ] E))
    (hρ : ∀ τ : AbsoluteGaloisGroup ℚ, ρ (cycMod N τ) = σ.restrictNormalHom τ) :
    Nonempty (Expansion σ hg) := by
  obtain ⟨S, k, ψ, hd, he⟩ :=
    exists_prime_power_characters N ((generatorCharacter hg).comp ρ.toAdditive)
  refine ⟨⟨S, k, ψ, fun τ ↦ ?_⟩⟩
  rw [← hρ, ← Finset.sum_attach]
  refine (he (cycMod N τ)).trans ?_
  apply Finset.sum_congr rfl
  intro p _
  rw [cycMod_cast]

/-- The prime `q` as a unit at level `p ^ k`, with its uniformizer part removed. -/
def primePart (q p : Nat.Primes) (k : ℕ) : (ZMod (p.val ^ k))ˣ :=
  if h : q = p then 1 else ZMod.unitOfCoprime q.val
    (((Nat.coprime_primes q.property p.property).mpr
      (fun e ↦ h (Subtype.ext e))).pow_right k)

variable {σ hg} (c : Expansion σ hg)

/-- The contribution of a prime-power factor of the conductor to a Frobenius value. -/
def frobTerm (q p : Nat.Primes) : T := c.ψ p (.ofMul (primePart q p (c.k p)))

/-- The contribution of a prime-power factor of the conductor to complex conjugation. -/
def signTerm (p : Nat.Primes) : T := c.ψ p (.ofMul (-1))

end SectionConjecture.Standard.BrauerRat
