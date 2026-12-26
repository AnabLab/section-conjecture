import SectionConjecture.PartI.HermiteMinkowski
import OAI.NumberTheory.Transcendence.Arith.Local.Adic

/-!
# Radicals unramified outside a set of primes

Unit radicals of degree invertible in the residue field are fixed by inertia, by uniqueness
of a simple-root lift. Consequently, if `p, q ∈ S`, all `q`-power radicals of `p`, and all
`q`-power roots of unity, belong to the fixed field of `ramKernel`.

This is the elementary ramification calculation used in Neukirch--Schmidt--Wingberg,
*Cohomology of Number Fields*, second edition, §10.8 (Theorem 10.8.1).
-/

noncomputable section

namespace SectionConjecture.Standard

open IsLocalRing Polynomial PartI
open OAI.NumberTheory.Transcendence.Arith.Local (eq_of_simple)

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A prime distinct from the residue characteristic is a unit in a valuation ring.
The residue characteristic is allowed to be zero. -/
theorem isUnit_natCast_of_prime_ne_residueChar (W : ValuationSubring L) {r : ℕ}
    (hr : r.Prime) (hW : ringChar (ResidueField W) ≠ r) : IsUnit (r : W) := by
  rw [← residue_ne_zero_iff_isUnit, map_natCast]
  intro h
  have hd := (ringChar.spec (ResidueField W) r).mp h
  rcases hr.eq_one_or_self_of_dvd _ hd with h1 | h2
  · exact (CharP.ringChar_ne_one (R := ResidueField W)) h1
  · exact hW h2

/-- Inertia fixes a radical of a rational integer if both its degree and the integer
are units in the valuation ring (NSW, §10.8, elementary tame ramification calculation). -/
theorem inertia_fix_natCast_radical {W : ValuationSubring L} {n r : ℕ}
    (hn : IsUnit (n : W)) (hn0 : n ≠ 0) (hr : IsUnit (r : W))
    {τ : W.decompositionSubgroup K} (hτ : τ ∈ ValuationSubring.inertiaSubgroup K W)
    {a : L} (ha : a ^ n = r) : (τ : Gal(L/K)) a = a := by
  have hva : W.valuation a = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le hn0).mp
    rw [← map_pow, ha]
    exact (W.valuation_eq_one_iff (r : W)).mp hr
  have haW : a ∈ W := (W.valuation_le_one_iff a).mp hva.le
  let t : W := ⟨a, haW⟩
  have ht : IsUnit t := (W.valuation_eq_one_iff t).mpr hva
  have hpow : t ^ n = r := Subtype.ext ha
  have hτ' : ∀ c : ResidueField W, τ • c = c := fun c ↦
    congrArg (fun f : ResidueField W ≃+* ResidueField W ↦ f c) hτ
  have hres : residue W (τ • t) = residue W t := by
    rw [ResidueField.residue_smul, hτ']
  have hτpow : (τ • t) ^ n = r := by
    apply Subtype.ext
    change (τ : Gal(L/K)) a ^ n = (r : L)
    rw [← map_pow, ha, map_natCast]
  have he : t = τ • t := eq_of_simple (f := X ^ n - C (r : W))
    (by simp [hpow]) (by simp [hτpow]) hres.symm
    (by simpa [derivative_X_pow] using hn.mul (ht.pow (n - 1)))
  exact (congrArg Subtype.val he).symm

variable [IsAlgClosure K L]

/-- Every radical of a prime `p ∈ S` of `q`-power degree, for `q ∈ S`, lies in `K_S`.
The same assertion includes roots of unity by allowing the radicand to be `1`.
This is the elementary unramified-radical calculation of NSW, §10.8. -/
theorem natCast_radical_mem_fixedField_ramKernel (S : Set ℕ) {p q : ℕ}
    (hp : p.Prime) (hpS : p ∈ S) (hq : q.Prime) (hqS : q ∈ S) (n : ℕ)
    {r : ℕ} (hr : r = p ∨ r = 1) {a : L} (ha : a ^ q ^ n = r) :
    a ∈ IntermediateField.fixedField (ramKernel K L S) := by
  have : Algebra.IsAlgebraic K L := IsAlgClosure.isAlgebraic
  let E := IntermediateField.adjoin K {a}
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have hfix (σ : Gal(L/K)) (hσ : σ a = a) : σ ∈ E.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    have he : σ.toAlgHom.comp E.val = E.val := by
      apply IntermediateField.adjoin_algHom_ext
      intro x hx
      obtain rfl : x = a := Set.mem_singleton_iff.mp hx
      exact hσ
    exact fun x hx ↦ AlgHom.congr_fun he ⟨x, hx⟩
  have hle : ramKernel K L S ≤ E.fixingSubgroup := by
    refine Subgroup.topologicalClosure_minimal _ ?_ E.fixingSubgroup_isClosed
    change Subgroup.closure (Group.conjugatesOfSet (inertiaOutside K L S)) ≤ _
    apply (Subgroup.closure_le E.fixingSubgroup).mpr
    intro σ hσ
    obtain ⟨τ, ⟨W, hW, υ, hυ, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hσ
    obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
    apply hfix
    have hqW : IsUnit (q : W) :=
      isUnit_natCast_of_prime_ne_residueChar W hq (fun h ↦ hW (h ▸ hqS))
    have hrW : IsUnit (r : W) := by
      rcases hr with rfl | rfl
      · exact isUnit_natCast_of_prime_ne_residueChar W hp (fun h ↦ hW (h ▸ hpS))
      · simp
    have hg : (g⁻¹ a) ^ q ^ n = (r : L) := by rw [← map_pow, ha, map_natCast]
    have h := inertia_fix_natCast_radical (K := K) (by simpa using hqW.pow n)
      (pow_ne_zero n hq.ne_zero) hrW hυ hg
    change g ((υ : Gal(L/K)) (g⁻¹ a)) = a
    rw [h, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  exact (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ ↦
    (IntermediateField.mem_fixingSubgroup_iff E σ).mp (hle hσ) a
      (IntermediateField.mem_adjoin_simple_self K a)

end SectionConjecture.Standard
