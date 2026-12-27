import SectionConjecture.Standard.TateDuality
import SectionConjecture.Standard.GlobalEulerProduct
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Real
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.InvariantMap
import SectionConjecture.Standard.BrauerReciprocity.CyclotomicSplitting
import SectionConjecture.Standard.BrauerReciprocity.RealCyclic
import SectionConjecture.Standard.BrauerReciprocity.LocalInvariant
import SectionConjecture.Standard.BrauerReciprocity.Corestriction
import SectionConjecture.Standard.BrauerReciprocity.Factors
import SectionConjecture.Standard.BrauerReciprocity.Padic
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.BrBaseChange
import SectionConjecture.Standard.PadicSylow
import SectionConjecture.Standard.BrauerReciprocity.Cyclic
import SectionConjecture.Standard.BrauerReciprocity.Inertia
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.DegreeTwoDescent
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion

/-! # The sum formula over the rational field -/

open TauCeti TauCeti.ClassFieldTheory
open scoped BigOperators

noncomputable section

namespace SectionConjecture.Standard.BrauerRat

local notation "T" => AddCircle (1 : ℚ)

/-- Classes satisfying reciprocity, with the finite support needed for additivity. -/
def reciprocity : AddSubgroup (Br ℚ) where
  carrier := {x | Function.HasFiniteSupport (fun p ↦ finiteInv p x) ∧
    (∑ᶠ p, finiteInv p x) + infiniteInv x = 0}
  zero_mem' := by simp [Function.HasFiniteSupport]
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    simp only [Set.mem_ofPred_eq, map_add]
    refine ⟨?_, ?_⟩
    · exact (Set.Finite.union hx hy).subset (Function.support_add _ _)
    · rw [finsum_add_distrib hx hy, add_add_add_comm, hx', hy', add_zero]
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    simp only [Set.mem_ofPred_eq, map_neg]
    refine ⟨?_, ?_⟩
    · change (Function.support (-(fun p ↦ finiteInv p x))).Finite
      rw [Function.support_neg]
      exact hx
    · rw [finsum_neg_distrib, ← neg_add, hx', neg_zero]

/-- At a positive prime the Frobenius contribution is concentrated at that prime.
At `-1` the real place supplies it. In either case it cancels the local unit terms. -/
theorem mem_reciprocity_of_local {x : Br ℚ} (a : Option Nat.Primes) (S : Finset Nat.Primes)
    (v : Nat.Primes → T)
    (h : ∀ p : Nat.Primes, finiteInv p x =
      (if a = some p then ∑ q ∈ S, v q else 0) - (if p ∈ S then v p else 0))
    (hr : infiniteInv x = if a = none then ∑ q ∈ S, v q else 0) : x ∈ reciprocity := by
  let s := S ∪ a.toFinset
  have hs : Function.support (fun p ↦ finiteInv p x) ⊆ (s : Set Nat.Primes) := by
    rw [Function.support_subset_iff']
    intro p hp
    simp only [s, Finset.mem_coe, Finset.mem_union, Option.mem_toFinset, not_or] at hp
    simp [h, hp.1, show a ≠ some p from hp.2]
  refine ⟨s.finite_toSet.subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs, hr]
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  have hv : (∑ p ∈ s, if p ∈ S then v p else 0) = ∑ p ∈ S, v p := by
    rw [← Finset.sum_filter, show s.filter (· ∈ S) = S by ext p; simp [s]]
  rw [hv]
  cases a with
  | none => simp
  | some p => simp [s]

/-- It suffices to check a homomorphism out of the nonzero rationals on the sign
and on the positive primes. -/
theorem mem_of_generators {A : Type} [AddCommGroup A] (H : AddSubgroup A)
    (f : Additive ℚˣ →+ A) (hm : f (.ofMul (-1)) ∈ H)
    (hp : ∀ q : Nat.Primes, f (.ofMul (primeUnit q)) ∈ H) (a : Additive ℚˣ) : f a ∈ H := by
  have he := eq_top_of_neg_one_of_prime (H.comap f) hm hp
  change a ∈ H.comap f
  rw [he]
  exact AddSubgroup.mem_top _

variable {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] [IsGalois ℚ E]
    {σ : E →ₐ[ℚ] SeparableClosure ℚ} {g : E ≃ₐ[ℚ] E}
    {hg : ∀ τ, τ ∈ Subgroup.zpowers g} (c : Expansion σ hg)

/-- The finite local invariant of a cyclic algebra whose character has a
prime-power expansion. At `p`, the uniformizer contributes arithmetic Frobenius
on every prime-to-`p` factor and acts trivially on the `p`-power factor. A local
unit acts by its inverse on the `p`-power factor and trivially on the others.

Milne, *Class Field Theory*, ch. III, §3 (invariant and Artin pairing), ch. VII,
Example 8.2 and the proof of Lemma 8.5. The comparison needed here is between
TauCeti's `invMap` on a restricted cyclic class and this explicit local character
evaluation, including the ramified factors. The factors prime to `p` are unramified at `p`; the
`p`-power factor is treated in `LocalInvariant.invMap_charClass_pow` by class field theory. -/
theorem finiteInv_cyclicBr (p : Nat.Primes) (a : ℚˣ) (d : ℤ) (b : ℤ)
    (u : (ZMod (p.val ^ c.k p))ˣ) (hb : ¬(p.val : ℤ) ∣ b)
    (hu : (u : ZMod (p.val ^ c.k p)) = b) (ha : (a : ℚ) = (p.val : ℚ) ^ d * b) :
    finiteInv p (cyclicBr σ hg (.ofMul a)) =
      d • (∑ ℓ ∈ c.S, frobTerm c p ℓ) - if p ∈ c.S then c.ψ p (.ofMul u) else 0 := by
  have hp : Fact p.val.Prime := ⟨p.property⟩
  have hv : padicValRat p.val a = d := by
    have hp0 : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.property.ne_zero
    have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.2 fun h ↦ hb (h ▸ dvd_zero _)
    rw [ha, padicValRat.mul (zpow_ne_zero _ hp0) hb0, padicValRat.zpow,
      padicValRat.self p.property.one_lt, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hb]
    simp
  have hterm (ℓ : Nat.Primes) : LocalInvariant.localTerm c p ℓ a =
      d • frobTerm c p ℓ - if p = ℓ then c.ψ p (.ofMul u) else 0 := by
    rcases eq_or_ne p ℓ with rfl | h
    · have h0 : frobTerm c p p = 0 := by
        rw [frobTerm, primePart, dite_eq_left rfl]
        exact map_zero (c.ψ p)
      rw [LocalInvariant.localTerm_self c p a d b u hb hu ha, h0, smul_zero, zero_sub,
        ite_eq_left rfl]
    · rw [LocalInvariant.localTerm_of_ne c h, hv, ite_eq_right h, sub_zero]
  rw [LocalInvariant.finiteInv_cyclicBr_eq_sum, Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ,
    Finset.sum_sub_distrib, Finset.smul_sum, Finset.sum_ite_eq]

/-- A positive prime contributes a Frobenius term at that prime and the negative
unit terms at the other primes dividing the conductor. -/
theorem finiteInv_prime (p q : Nat.Primes) :
    finiteInv p (cyclicBr σ hg (.ofMul (primeUnit q))) =
      (if q = p then ∑ ℓ ∈ c.S, frobTerm c q ℓ else 0) -
        (if p ∈ c.S then frobTerm c q p else 0) := by
  by_cases h : q = p
  · subst q
    have hu : ¬(p.val : ℤ) ∣ 1 := by exact_mod_cast p.property.not_dvd_one
    have hl := finiteInv_cyclicBr c p (primeUnit p) 1 1 1 hu (by simp) (by simp [primeUnit])
    simpa [frobTerm, primePart] using hl
  · have hu : ¬(p.val : ℤ) ∣ (q.val : ℤ) := by
      rw [Int.natCast_dvd_natCast, Nat.dvd_prime q.property]
      exact fun he ↦ he.elim p.property.ne_one (fun e ↦ h (Subtype.ext e.symm))
    have hl := finiteInv_cyclicBr c p (primeUnit q) 0 q.val (primePart q p (c.k p)) hu
      (by simp [primePart, h]) (by simp [primeUnit])
    simpa [h, frobTerm] using hl

/-- At the sign generator only unit terms remain at the finite places. -/
theorem finiteInv_neg_one (p : Nat.Primes) :
    finiteInv p (cyclicBr σ hg (.ofMul (-1))) =
      -(if p ∈ c.S then signTerm c p else 0) := by
  have hu : ¬(p.val : ℤ) ∣ 1 := by exact_mod_cast p.property.not_dvd_one
  have hl := finiteInv_cyclicBr c p (-1) 0 (-1) (-1) (by simpa using hu) (by simp) (by simp)
  simpa [signTerm] using hl

include c in
set_option maxRecDepth 2500 in
/-- Reciprocity for a cyclic algebra whose character has a prime-power expansion. -/
theorem cyclicBr_mem_reciprocity
    (a : Additive ℚˣ) : cyclicBr σ hg a ∈ reciprocity := by
  refine mem_of_generators reciprocity (cyclicBr σ hg) ?_ (fun q ↦ ?_) a
  · exact mem_reciprocity_of_local (x := cyclicBr σ hg (.ofMul (-1))) none c.S
      (signTerm c) (by simpa using finiteInv_neg_one c) (by simpa using infiniteInv_neg_one c)
  · exact mem_reciprocity_of_local (x := cyclicBr σ hg (.ofMul (primeUnit q))) (some q)
      c.S (frobTerm c q) (by simpa using (fun p ↦ finiteInv_prime c p q))
        (by simp only [reduceCtorEq, ↓reduceIte]; exact realInv_prime σ hg q)

end SectionConjecture.Standard.BrauerRat

end

namespace SectionConjecture.Standard

open BrauerRat

set_option maxRecDepth 2500 in
/-- **Standard result.** The reciprocity sum in the Albert–Brauer–Hasse–Noether
sequence for the rational field. See J. S. Milne, *Class Field Theory*, Chapter VIII,
Theorem 4.2 (p. 250) and Example 4.4(b), with `K = ℚ`.

Mathlib, openai/math and TauCeti were searched for the global sum formula. TauCeti
supplies the local invariant maps, and the ClassFieldTheory dependency states
reciprocity in terms of Artin maps. This needs further decomposition. -/
theorem finsum_invMap_rat_add_realInv_eq_zero (x : Br ℚ) :
    (∑ᶠ ℓ : Nat.Primes, invMap ℚ_[ℓ.val] (brBaseChange ℚ ℚ_[ℓ.val] x)) +
      realInv (brBaseChange ℚ ℝ x) = 0 := by
  suffices hx : x ∈ reciprocity by
    refine Eq.trans (congrArg₂ (· + ·) (finsum_congr ?_) ?_) hx.2
    · intro p
      rw [finiteInv, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    · rw [infiniteInv, AddMonoidHom.comp_apply]
  obtain ⟨E, hfin, hgal, hcyc, ⟨N, hn, ⟨i⟩⟩, z, hz⟩ :=
    exists_cyclic_cyclotomic_splitting ℚ x
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  have hgen : ∀ τ, τ ∈ Subgroup.zpowers g := (Subgroup.eq_top_iff' _).mp hg
  obtain ⟨a, rfl⟩ := TauCeti.cyclicClass_surjective hgen z
  obtain ⟨ρ, hρ⟩ := exists_cycMod_factor E.val N i
  obtain ⟨c⟩ := exists_expansion E.val hgen N ρ hρ
  rw [← hz]
  have h := cyclicBr_mem_reciprocity c a
  rw [cyclicBr, AddMonoidHom.comp_apply] at h
  exact h

end SectionConjecture.Standard
