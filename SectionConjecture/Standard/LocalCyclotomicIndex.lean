import Mathlib.FieldTheory.KummerPolynomial
import SectionConjecture.Standard.LocalDivisibleVanishing
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic

/-!
# Prime divisibility of indices above the local cyclotomic tower

An open subgroup containing a subgroup which fixes all `q`-power roots of unity can be
refined, still containing that subgroup, with relative index divisible by `q`.
The arithmetic input is that the deep unit filtration of a local field contains no nontrivial
root of unity (`disjoint_rootsOfUnity_unitFiltration`). The successive cyclotomic extensions
beyond the roots already in a finite local field have degree `q`.
-/

namespace SectionConjecture.Standard

open TauCeti IntermediateField Module Polynomial

private theorem exists_missing_prime_power_root (L : Type) [Field L] [CharZero L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {q : ℕ} (hq : q.Prime) : ∃ k : ℕ, ¬ ∃ ζ : L, IsPrimitiveRoot ζ (q ^ k) := by
  let d := natCastValuation L q (Nat.cast_ne_zero.mpr hq.ne_zero) + 1
  let U := unitFiltration L 0
  let D := (unitFiltration L d).subgroupOf U
  have : Finite (U ⧸ D) := inferInstance
  refine ⟨Nat.card (U ⧸ D), ?_⟩
  rintro ⟨ζ, hζ⟩
  let k := Nat.card (U ⧸ D)
  have : NeZero (q ^ k) := ⟨pow_ne_zero _ hq.ne_zero⟩
  change IsPrimitiveRoot ζ (q ^ k) at hζ
  have hdis : Disjoint (rootsOfUnity (q ^ k) L) (unitFiltration L d) := by
    refine disjoint_rootsOfUnity_unitFiltration
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ hq.ne_zero)) fun p hp hpL hd ↦ ?_
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
    have hp2 := hp.two_le
    have : 1 ≤ p - 1 := by omega
    exact (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_left _ (by omega))
  let f : rootsOfUnity (q ^ k) L → U ⧸ D := fun x ↦ QuotientGroup.mk
    ⟨x.1, rootsOfUnity_le_unitFiltration_zero L (pow_ne_zero _ hq.ne_zero) x.2⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hmem : (⟨x.1, rootsOfUnity_le_unitFiltration_zero L
        (pow_ne_zero _ hq.ne_zero) x.2⟩ : U)⁻¹ *
        ⟨y.1, rootsOfUnity_le_unitFiltration_zero L (pow_ne_zero _ hq.ne_zero) y.2⟩ ∈ D :=
      QuotientGroup.eq.mp hxy
    have h1 := Subgroup.disjoint_def.mp hdis (mul_mem (inv_mem x.2) y.2) hmem
    exact Subtype.ext (inv_mul_eq_one.mp h1)
  have hcard := Nat.card_le_card_of_injective f hf
  rw [hζ.card_rootsOfUnity] at hcard
  exact (Nat.lt_pow_self hq.one_lt).not_ge hcard

private theorem exists_prime_power_root_finrank (L Ω : Type) [Field L] [CharZero L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Field Ω] [CharZero Ω] [Algebra L Ω] [IsSepClosed Ω]
    {q : ℕ} (hq : q.Prime) (hμq : ∃ η : L, IsPrimitiveRoot η q) :
    ∃ (k : ℕ) (ξ : Ω), IsPrimitiveRoot ξ (q ^ k) ∧ finrank L L⟮ξ⟯ = q := by
  classical
  have hmissing := exists_missing_prime_power_root L hq
  have hm0 : Nat.find hmissing ≠ 0 := by
    intro hm
    have := Nat.find_spec hmissing
    simp only [hm, pow_zero, IsPrimitiveRoot.one_right_iff, exists_eq] at this
    exact this trivial
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hmiss : ¬ ∃ ζ : L, IsPrimitiveRoot ζ (q ^ (k + 1)) := by
    simpa only [hk, Nat.succ_eq_add_one] using Nat.find_spec hmissing
  obtain ⟨ζ, hζ⟩ : ∃ ζ : L, IsPrimitiveRoot ζ (q ^ k) :=
    not_not.mp (Nat.find_min hmissing (by omega))
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (q ^ k) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have : NeZero (q ^ (k + 1) : ℕ) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have : NeZero ((q ^ (k + 1) : ℕ) : Ω) := ⟨Nat.cast_ne_zero.mpr (pow_ne_zero _ hq.ne_zero)⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (q ^ (k + 1))
  have hξq : IsPrimitiveRoot (ξ ^ q) (q ^ k) :=
    hξ.pow (pow_pos hq.pos _) (pow_succ' q k)
  obtain ⟨a, _, ha⟩ := (hζ.map_of_injective (algebraMap L Ω).injective).eq_pow_of_pow_eq_one
    hξq.pow_eq_one
  let c : L := ζ ^ a
  have hc : algebraMap L Ω c = ξ ^ q := by simpa [c] using ha
  have hξ0 : ξ ≠ 0 := hξ.ne_zero (pow_ne_zero _ hq.ne_zero)
  have hc0 : c ≠ 0 := fun h ↦ (pow_ne_zero q hξ0) (by simpa [h] using hc.symm)
  have hnot : ¬ ∃ b : L, algebraMap L Ω b = ξ := by
    rintro ⟨b, hb⟩
    exact hmiss ⟨b, (IsPrimitiveRoot.map_iff_of_injective
      (algebraMap L Ω).injective).mp (hb.symm ▸ hξ)⟩
  obtain ⟨η, hη⟩ := hμq
  have hirr : Irreducible (X ^ q - C c) := by
    refine X_pow_sub_C_irreducible_of_prime hq fun b hb ↦ hnot ?_
    have hb0 : b ≠ 0 := fun h ↦ hc0 (by simpa [h, hq.ne_zero] using hb.symm)
    have hratio : (ξ / algebraMap L Ω b) ^ q = 1 := by
      rw [div_pow, ← hc, ← map_pow, hb, div_self (by simpa using hc0)]
    obtain ⟨r, _, hr⟩ := (hη.map_of_injective (algebraMap L Ω).injective).eq_pow_of_pow_eq_one
      hratio
    refine ⟨η ^ r * b, ?_⟩
    rw [map_mul, map_pow, hr]
    exact div_mul_cancel₀ _ (by simpa using hb0)
  have hroot : aeval ξ (X ^ q - C c) = 0 := by simp [hc]
  have hint : IsIntegral L ξ := ⟨X ^ q - C c, monic_X_pow_sub_C c hq.ne_zero, hroot⟩
  have hmin : minpoly L ξ = X ^ q - C c := by
    simpa [(monic_X_pow_sub_C c hq.ne_zero).leadingCoeff] using
      (minpoly.eq_of_irreducible hirr hroot).symm
  refine ⟨k + 1, ξ, hξ, ?_⟩
  rw [IntermediateField.adjoin.finrank hint, hmin, natDegree_X_pow_sub_C]

/-- If a subgroup of a local absolute Galois group fixes all `q`-power roots of unity,
every open subgroup containing it has a refinement of relative index divisible by `q`.
See Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed., Theorem 7.1.8. -/
theorem exists_open_dvd_relIndex_of_rootsOfUnity (K : Type) [Field K] [CharZero K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {H : Subgroup (AbsoluteGaloisGroup K)} {q : ℕ} (hq : q.Prime)
    (hμ : ∀ (k : ℕ) (h : H) (x : KummerCoeff K (q ^ k)), h • x = x)
    (V : OpenSubgroup (AbsoluteGaloisGroup K)) (hV : H ≤ V) :
    ∃ W : OpenSubgroup (AbsoluteGaloisGroup K), H ≤ W ∧ W ≤ V ∧
      q ∣ (W : Subgroup (AbsoluteGaloisGroup K)).relIndex V := by
  have hfix (k : ℕ) {ξ : SeparableClosure K} (hξ : IsPrimitiveRoot ξ (q ^ k)) :
      ξ ∈ fixedField H := by
    have : NeZero (q ^ k) := ⟨pow_ne_zero _ hq.ne_zero⟩
    rw [mem_fixedField_iff]
    intro g hg
    exact congrArg (fun z : KummerCoeff K (q ^ k) ↦ ((z.toMul : (SeparableClosure K)ˣ) :
      SeparableClosure K)) (hμ k ⟨g, hg⟩ (Additive.ofMul hξ.toRootsOfUnity))
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (q : SeparableClosure K) := ⟨Nat.cast_ne_zero.mpr hq.ne_zero⟩
  obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (SeparableClosure K) q
  have hHη : H ≤ K⟮η⟯.fixingSubgroup := by
    rw [← IntermediateField.le_iff_le, adjoin_simple_le_iff]
    exact hfix 1 (by simpa using hη)
  have : FiniteDimensional K K⟮η⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral η)
  let V₀ : OpenSubgroup (AbsoluteGaloisGroup K) :=
    V ⊓ ⟨K⟮η⟯.fixingSubgroup, K⟮η⟯.fixingSubgroup_isOpen⟩
  have hHV₀ : H ≤ V₀ := le_inf hV hHη
  let L := fixedField (V₀ : Subgroup (AbsoluteGaloisGroup K))
  have hL : L.fixingSubgroup = (V₀ : Subgroup (AbsoluteGaloisGroup K)) :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, V₀.isClosed⟩
  have : FiniteDimensional K L := by
    rw [← InfiniteGalois.isOpen_iff_finite, hL]
    exact V₀.isOpen
  let := finiteIntermediateFieldValuativeRel K (SeparableClosure K) L
  let := finiteIntermediateFieldTopology K (SeparableClosure K) L
  have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) L
  have hηL : η ∈ L := by
    rw [mem_fixedField_iff]
    intro g hg
    exact (mem_fixingSubgroup_iff _ _).mp hg.2 η (mem_adjoin_simple_self K η)
  obtain ⟨k, ξ, hξ, hdeg⟩ := exists_prime_power_root_finrank L (SeparableClosure K) hq
    ⟨⟨η, hηL⟩, (IsPrimitiveRoot.map_iff_of_injective L.val.injective).mp hη⟩
  let E := L⟮ξ⟯
  let J := E.restrictScalars K
  have : FiniteDimensional L E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ξ)
  have : FiniteDimensional K E := Module.Finite.trans L E
  have : FiniteDimensional K J := by
    change FiniteDimensional K E
    infer_instance
  have : Module.Free K L := Module.Free.of_divisionRing K L
  have : Module.Free L E := Module.Free.of_divisionRing L E
  have hdim : finrank K J = finrank K L * q := by
    change finrank K E = _
    exact (finrank_mul_finrank K L E).symm.trans
      (congrArg (fun d ↦ finrank K L * d) hdeg)
  have hLJ : L ≤ J := fun x hx ↦ E.algebraMap_mem ⟨x, hx⟩
  have hHJ : H ≤ J.fixingSubgroup := by
    rw [← IntermediateField.le_iff_le]
    have hLH : L ≤ fixedField H :=
      (IntermediateField.le_iff_le H L).mpr (hL.symm ▸ hHV₀)
    change E ≤ IntermediateField.extendScalars hLH
    rw [adjoin_simple_le_iff]
    exact hfix k hξ
  let W : OpenSubgroup (AbsoluteGaloisGroup K) := ⟨J.fixingSubgroup, J.fixingSubgroup_isOpen⟩
  have hWV₀ : (W : Subgroup (AbsoluteGaloisGroup K)) ≤ V₀ := by
    rw [← hL]
    exact fixingSubgroup_le hLJ
  refine ⟨W, hHJ, hWV₀.trans inf_le_left, ?_⟩
  have hV₀f : (V₀ : Subgroup (AbsoluteGaloisGroup K)).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  have hi : (W : Subgroup (AbsoluteGaloisGroup K)).relIndex V₀ = q := by
    apply Nat.mul_right_cancel (show 0 < (V₀ : Subgroup (AbsoluteGaloisGroup K)).index from
      Nat.pos_of_ne_zero hV₀f.index_ne_zero)
    rw [Subgroup.relIndex_mul_index hWV₀, ← hL,
      ← finrank_eq_fixingSubgroup_index (SeparableClosure K) J,
      ← finrank_eq_fixingSubgroup_index (SeparableClosure K) L, hdim, Nat.mul_comm]
  have hmul := Subgroup.relIndex_mul_relIndex (W : Subgroup (AbsoluteGaloisGroup K))
    (V₀ : Subgroup (AbsoluteGaloisGroup K)) (V : Subgroup (AbsoluteGaloisGroup K)) hWV₀
    (show (V₀ : Subgroup (AbsoluteGaloisGroup K)) ≤ V from inf_le_left)
  have hd : q ∣ (W : Subgroup (AbsoluteGaloisGroup K)).relIndex V₀ *
      (V₀ : Subgroup (AbsoluteGaloisGroup K)).relIndex V := by
    rw [hi]
    exact dvd_mul_right _ _
  exact hd.trans (dvd_of_eq hmul)

end SectionConjecture.Standard
