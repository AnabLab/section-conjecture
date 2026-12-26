import SectionConjecture.Standard.SIdeles

/-!
# Divisibility of the `S`-units of `K_S`

The proof by inertia is independent of local divisibility. It is also used in the proof
of Neukirch–Schmidt–Wingberg, Corollary 10.11.6, via the idèle class exact sequence.
-/

namespace SectionConjecture.Standard

open PartI TauCeti

section SUnitRoots

variable {Kb : Type} [Field Kb] {S : Finset ℕ} {n : ℕ}

/-- Clearing denominators by the same power of the primes in `S` works for an `n`-th root. -/
private theorem sUnits_of_pow (hn : 0 < n) {u : Kbˣ} (hu : u ^ n ∈ sUnits Kb S) :
    u ∈ sUnits Kb S := by
  obtain ⟨k, h, h'⟩ := hu
  let a := (∏ p ∈ S.filter Nat.Prime, (p : Kb)) ^ k
  have ha : IsIntegral ℤ a := (IsIntegral.prod _ fun p _ ↦ isIntegral_natCast p).pow k
  have aux (z : Kb) (hz : IsIntegral ℤ (a * z ^ n)) : IsIntegral ℤ (a * z) := by
    apply IsIntegral.of_pow hn
    rw [mul_pow, show a ^ n = a ^ (n - 1) * a by
      rw [← pow_succ, Nat.sub_add_cancel hn], mul_assoc]
    exact (ha.pow _).mul hz
  refine ⟨k, aux _ ?_, aux _ ?_⟩
  · rwa [← Units.val_pow_eq_pow_val]
  · rwa [← Units.val_pow_eq_pow_val, inv_pow]

/-- An `S`-unit is a unit in every valuation ring of residue characteristic outside `S`. -/
private theorem sUnits_isUnit (W : ValuationSubring Kb)
    (hW : ringChar (IsLocalRing.ResidueField W) ∉ S) (u : sUnits Kb S) :
    ∃ z : W, (z : Kb) = (u : Kbˣ) ∧ IsUnit z := by
  obtain ⟨k, h, h'⟩ := u.2
  let N : ℕ := ∏ p ∈ S.filter Nat.Prime, p
  have hN : IsUnit ((N : W) ^ k) := by
    apply IsUnit.pow
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast]
    unfold N
    rw [Nat.cast_prod]
    refine Finset.prod_ne_zero_iff.mpr fun p hp hzero ↦ hW ?_
    obtain ⟨hpS, hpp⟩ := Finset.mem_filter.mp hp
    rwa [CharP.ringChar_of_prime_eq_zero hpp hzero]
  obtain ⟨b, hb⟩ := hN.exists_left_inv
  have mem (x : Kb) (hx : IsIntegral ℤ ((∏ p ∈ S.filter Nat.Prime, (p : Kb)) ^ k * x)) :
      x ∈ W := by
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := W))
    have he : algebraMap W Kb (b * y) = x := by
      rw [map_mul, hy, ← mul_assoc, ← Nat.cast_prod]
      have hbk := congrArg (algebraMap W Kb) hb
      rw [map_mul, map_pow, map_natCast, map_one] at hbk
      exact (congrArg (· * x) hbk).trans (one_mul _)
    exact he ▸ (b * y).property
  exact ⟨⟨_, mem _ h⟩, rfl, IsUnit.of_mul_eq_one ⟨_, mem _ h'⟩
    (Subtype.ext (Units.mul_inv (u : Kbˣ)))⟩

/-- Inertia fixes an `S`-unit if it fixes its `n`-th power and `n` is supported on `S`. -/
private theorem inertia_fix_sUnit {K : Type} [Field K] [Algebra K Kb] (hn : n ≠ 0)
    (hS : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S) {σ : Gal(Kb/K)} (hσ : σ ∈ inertiaOutside K Kb S)
    (y : SUnitCoeff Kb S) (h : σ • (n • y) = n • y) : σ • y = y := by
  obtain ⟨W, hW, τ, hτ, rfl⟩ := hσ
  have hnW : (n : IsLocalRing.ResidueField W) ≠ 0 := by
    intro he
    have hdvd := (ringChar.spec _ n).mp he
    rcases CharP.char_is_prime_or_zero (IsLocalRing.ResidueField W)
        (ringChar (IsLocalRing.ResidueField W)) with hp | hp
    · exact hW (hS _ hp hdvd)
    · rw [hp] at hdvd
      exact hn (Nat.eq_zero_of_zero_dvd hdvd)
  let u := (Additive.toMul y : sUnits Kb S)
  obtain ⟨z, hz, hu⟩ := sUnits_isUnit W hW u
  have hpow : (τ • z) ^ n = z ^ n := by
    have he := congrArg (fun a : SUnitCoeff Kb S ↦
      ((Additive.toMul a : sUnits Kb S) : Kbˣ).val) h
    change τ.1 (((u : Kbˣ) : Kb) ^ n) = ((u : Kbˣ) : Kb) ^ n at he
    rw [← hz, map_pow] at he
    apply Subtype.ext
    simpa using! he
  have hres : IsLocalRing.residue W (τ • z) = IsLocalRing.residue W z := by
    rw [IsLocalRing.ResidueField.residue_smul]
    exact congrArg (fun f : IsLocalRing.ResidueField W ≃+* IsLocalRing.ResidueField W ↦
      f (IsLocalRing.residue W z)) hτ
  -- The other factor of (τz)ⁿ − zⁿ reduces to n zⁿ⁻¹, a unit.
  have heq : τ • z = z := by
    have hs := geom_sum₂_mul (τ • z) z n
    rw [hpow, sub_self] at hs
    refine sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left fun hzero ↦ ?_)
    have hsum := congrArg (IsLocalRing.residue W) hzero
    simp only [map_sum, map_mul, map_pow, hres, geom_sum₂_self, _root_.map_zero] at hsum
    exact mul_ne_zero hnW (pow_ne_zero _ ((IsLocalRing.residue_ne_zero_iff_isUnit z).mpr hu)) hsum
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  change τ.1 ((u : Kbˣ) : Kb) = ((u : Kbˣ) : Kb)
  rw [← hz]
  exact congrArg Subtype.val heq

end SUnitRoots

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

-- Keep `[NumberField K]` and `[CharZero Kb]` in the statement, though the proof is more general.
set_option linter.unusedSectionVars false in
/-- **Standard result.** `E_S` is divisible by every integer whose prime factors lie in `S`: if
`x ∈ E_S` and `n` is such an integer, then `x = n • y` for some `y ∈ E_S` (written additively).
The `n`-th roots of `x` generate an extension of `K_S` unramified outside `S` and the infinite
places (Kummer theory), so they lie in `K_S`, and they are again `S`-units.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, proof of
Lemma 4.12 (a), p. 59 ("`E_S` is divisible by all integers that are units in `R_{K,S}`"). Piece
C-2 of the split on issue #2380. Searched Mathlib, TauCeti and openai/math: none has `E_S`. -/
theorem exists_nsmul_eq_of_unitsS (S : Finset ℕ) {n : ℕ} (hS : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S)
    (x : FixedPoints.addSubgroup (ramKernel K Kb S) (SUnitCoeff Kb S)) :
    ∃ y : FixedPoints.addSubgroup (ramKernel K Kb S) (SUnitCoeff Kb S), n • y = x := by
  have : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic
  have hn : 0 < n := by
    by_contra! h
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (S.sup id + 1)
    have hpS := hS p hprime (by rw [Nat.eq_zero_of_le_zero h]; exact dvd_zero _)
    exact Nat.not_succ_le_self _ (hp.trans (Finset.le_sup (f := id) hpS))
  let u := (Additive.toMul x.val : sUnits Kb S)
  let := IsAlgClosure.isAlgClosed K (K := Kb)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((u : Kbˣ) : Kb) hn
  have ha0 : a ≠ 0 := fun h ↦ (u : Kbˣ).ne_zero (ha.symm.trans (by rw [h, zero_pow hn.ne']))
  let v := Units.mk0 a ha0
  have hv : v ^ n = (u : Kbˣ) := Units.ext ha
  let y : SUnitCoeff Kb S := Additive.ofMul
    (⟨v, sUnits_of_pow hn (hv.symm ▸ u.property)⟩ : sUnits Kb S)
  have hy : n • y = x.val := Additive.toMul.injective (Subtype.ext hv)
  -- Every conjugate of y is fixed by inertia since its n-th power is a conjugate of x.
  let T := MulAction.stabilizer Gal(Kb/K) y
  have hle : ramKernel K Kb S ≤ T := by
    refine Subgroup.topologicalClosure_minimal _ ?_
      (Subgroup.isClosed_of_isOpen T (stabilizer_isOpen _ _))
    refine le_trans (Subgroup.normalClosure_le_normal ?_) T.normalCore_le
    intro σ hσ g
    have hmem : σ ∈ ramKernel K Kb S :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hσ)
    have hg : σ • (n • (g⁻¹ • y)) = n • (g⁻¹ • y) := by
      rw [smul_comm n g⁻¹, hy]
      exact (g⁻¹ • x : FixedPoints.addSubgroup (ramKernel K Kb S) (SUnitCoeff Kb S)).property
        ⟨σ, hmem⟩
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inertia_fix_sUnit hn.ne' hS hσ _ hg,
      smul_inv_smul]
  exact ⟨⟨y, fun σ ↦ hle σ.property⟩, Subtype.ext hy⟩

end SectionConjecture.Standard
