import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.PrincipalIdealDomain
import OAI.NumberTheory.Transcendence.Deep.Integral.Roots

/-!
# Separating two nodes of the special fibre

Remove two monic linear factors over the valuation ring. Separability after
reduction separates the two distinguished nodes from one another and from
the remaining nodes.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2.OuterNorm

open Polynomial IsLocalRing
open OAI.NumberTheory.Transcendence.Deep (aic_val)

/-- Read off the remaining nodes of a split separable polynomial after
factoring off two distinguished linear factors. -/
private theorem ordinary_nodes_of_separable {k : Type*} [Field k] {a b : k} {D : k[X]}
    (hm : D.Monic) (hs : D.Splits)
    (hsep : ((X - C a) * (X - C b) * D).Separable) :
    a ≠ b ∧ ∃ S : Finset k, a ∉ S ∧ b ∉ S ∧ S.card = D.natDegree ∧
      D = ∏ x ∈ S, (X - C x) := by
  have hab : a ≠ b := by
    intro e
    apply (irreducible_X_sub_C a).coprime_iff_not_dvd.mp hsep.of_mul_left.isCoprime
    simpa only [e] using dvd_refl (X - C b)
  let S : Finset k := ⟨D.roots, nodup_roots hsep.of_mul_right⟩
  refine ⟨hab, S, ?_, ?_, hs.natDegree_eq_card_roots.symm, hs.eq_prod_roots_of_monic hm⟩
  · intro h
    exact (irreducible_X_sub_C a).coprime_iff_not_dvd.mp
      hsep.isCoprime.of_mul_left_left
      (dvd_iff_isRoot.mpr (isRoot_of_mem_roots (show a ∈ D.roots from h)))
  · intro h
    exact (irreducible_X_sub_C b).coprime_iff_not_dvd.mp
      hsep.isCoprime.of_mul_left_right
      (dvd_iff_isRoot.mpr (isRoot_of_mem_roots (show b ∈ D.roots from h)))

/-- Reduction of the factorization is separable when the exponent is a unit. -/
private theorem separable_reduction {R k : Type*} [CommRing R] [Field k]
    (ρ : R →+* k) {ℓ : ℕ} {a b : R} {D : R[X]} (hunit : ρ (ℓ : R) ≠ 0)
    (hfac : (X - C a) * (X - C b) * D = X ^ ℓ - C (-1 : R)) :
    ((X - C (ρ a)) * (X - C (ρ b)) * D.map ρ).Separable := by
  have hmap := congrArg (fun p : R[X] ↦ p.map ρ) hfac
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_pow] at hmap
  rw [hmap]
  refine separable_X_pow_sub_C _ (by simpa only [_root_.map_natCast] using hunit) ?_
  rw [_root_.map_neg, _root_.map_one]
  exact neg_ne_zero.mpr one_ne_zero

/-- Factor the node polynomial over the valuation ring, starting at the
chosen branch. The only numerical restrictions are that there are at least
two nodes and the residue characteristic does not divide the exponent. -/
theorem exists_ordinary_nodes {K : Type*} [Field K] [IsAlgClosed K]
    (U : ValuationSubring K) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hunit : residue U (ℓ : U) ≠ 0)
    {η : K} (hη : η ^ ℓ = -1) :
    ∃ (a b : U) (D : U[X]), (a : K) = η ∧ residue U a ≠ residue U b ∧
      D.Monic ∧ D.natDegree = ℓ - 2 ∧ (X - C a) * (X - C b) * D = 1 + X ^ ℓ ∧
      ∃ S : Finset (ResidueField U), residue U a ∉ S ∧ residue U b ∉ S ∧
        S.card = ℓ - 2 ∧ D.map (residue U) = ∏ x ∈ S, (X - C x) := by
  have hpos : 0 < ℓ := by omega
  have hint : IsIntegral U (η ^ ℓ) := by
    rw [hη]
    exact (show IsIntegral U (1 : K) from isIntegral_one).neg
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow hpos hint
  have haℓ : a ^ ℓ = (-1 : U) := by
    apply IsFractionRing.injective U K
    rw [_root_.map_pow, ha, hη, _root_.map_neg, _root_.map_one]
  let F : U[X] := X ^ ℓ - C (-1 : U)
  have hm : F.Monic := monic_X_pow_sub_C _ hpos.ne'
  have hdeg : F.natDegree = ℓ := natDegree_X_pow_sub_C
  have hroot : F.IsRoot a := by simp [F, IsRoot.def, haℓ]
  obtain ⟨G, hG⟩ := dvd_iff_isRoot.mpr hroot
  have hmG : G.Monic := (monic_X_sub_C a).of_mul_monic_left (hG ▸ hm)
  rw [hG, (monic_X_sub_C a).natDegree_mul hmG, natDegree_X_sub_C] at hdeg
  obtain ⟨b, hb⟩ := aic_val U G hmG (by omega)
  obtain ⟨D, hD⟩ := dvd_iff_isRoot.mpr (show G.IsRoot b from hb)
  have hmD : D.Monic := (monic_X_sub_C b).of_mul_monic_left (hD ▸ hmG)
  rw [hD, (monic_X_sub_C b).natDegree_mul hmD, natDegree_X_sub_C] at hdeg
  have hdD : D.natDegree = ℓ - 2 := by omega
  have hfac : (X - C a) * (X - C b) * D = F := by rw [mul_assoc, ← hD, ← hG]
  have hsep := separable_reduction (residue U) hunit hfac
  obtain ⟨hab, S, haS, hbS, hcard, hprod⟩ := ordinary_nodes_of_separable
    (hmD.map (residue U)) (((aic_val U).splits hmD).map (residue U)) hsep
  refine ⟨a, b, D, ha, hab, hmD, hdD, ?_, S, haS, hbS,
    hcard.trans ((hmD.natDegree_map _).trans hdD), hprod⟩
  rw [hfac]
  simp only [F, _root_.map_neg, _root_.map_one, sub_neg_eq_add, add_comm]

end SectionConjecture.Phase2.OuterNorm
