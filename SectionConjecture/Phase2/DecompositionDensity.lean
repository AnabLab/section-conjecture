import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Topology.Algebra.Valued.NormedValued
import SectionConjecture.Phase2.LocalSection

/-!
# Rank-one approximation and decomposition groups

For the point transfer in §3 of *The p-adic section conjecture*, the
decomposition group of the chosen prolongation controls which algebraic
elements belong to the completion.
-/

namespace SectionConjecture.Phase2

/-- The value group of a maximal proper valuation subring is archimedean, as needed for the
completion in *The p-adic section conjecture*, §3 (`lem:point-transfer`) and §4
(`prop:first-stage`). -/
theorem mulArchimedean_valueGroup_of_isCoatom {M : Type*} [Field M] (W : ValuationSubring M)
    (hr : IsCoatom W) : MulArchimedean W.ValueGroup := by
  constructor
  intro α β hβ
  obtain ⟨x, rfl⟩ := W.valuation_surjective α
  obtain ⟨y, rfl⟩ := W.valuation_surjective β
  -- The elements bounded by powers of the value of y form a strict overring of W.
  let S : Subring M := {
    carrier := {z | ∃ n : ℕ, W.valuation z ≤ W.valuation y ^ n}
    zero_mem' := ⟨0, by simp⟩
    one_mem' := ⟨0, by simp⟩
    neg_mem' := by
      rintro a ⟨n, ha⟩
      exact ⟨n, (W.valuation.map_neg a).trans_le ha⟩
    add_mem' := by
      rintro a b ⟨m, ha⟩ ⟨n, hb⟩
      rcases W.valuation.map_add' a b with h | h
      · exact ⟨m, h.trans ha⟩
      · exact ⟨n, h.trans hb⟩
    mul_mem' := by
      rintro a b ⟨m, ha⟩ ⟨n, hb⟩
      refine ⟨m + n, ?_⟩
      rw [map_mul, pow_add]
      exact mul_le_mul ha hb zero_le zero_le
  }
  have hWS : W.toSubring ≤ S := fun z hz ↦ ⟨0, by simpa using hz⟩
  let Z := W.ofLE S hWS
  have hyZ : y ∈ Z := ⟨1, (pow_one _).ge⟩
  have hlt : W < Z := ⟨hWS, fun h ↦ hβ.not_ge ((W.valuation_le_one_iff y).mpr (h hyZ))⟩
  change x ∈ Z
  rw [hr.2 Z hlt]
  exact ValuationSubring.mem_top x

open MonoidWithZeroHom in
/-- A maximal proper valuation subring admits a real-valued rank-one valuation,
as needed for the completion in *The p-adic section conjecture*, §3
(`lem:point-transfer`) and §4 (`prop:first-stage`). -/
theorem rankOne_of_isCoatom {M : Type*} [Field M] (W : ValuationSubring M)
    (hr : IsCoatom W) : Nonempty W.valuation.RankOne := by
  have : W.valuation.IsNontrivial := not_not.mp (mt W.eq_top_iff.mpr hr.1)
  have := mulArchimedean_valueGroup_of_isCoatom W hr
  exact Valuation.nonempty_rankOne_iff_mulArchimedean.mpr
    (MulArchimedean.comap ValueGroup₀.embedding.toMonoidHom ValueGroup₀.embedding_strictMono)

/-- A power of a value below one falls below every nonzero value of a maximal proper
valuation subring. This chooses depths avoiding a fixed point in *The p-adic section
conjecture*, §3 (`lem:local-normal-form`). -/
theorem exists_pow_lt_valuation_of_isCoatom {M : Type*} [Field M] {W : ValuationSubring M}
    (hr : IsCoatom W) {x y : M} (hx : W.valuation x < 1) (hy : y ≠ 0) :
    ∃ n : ℕ, W.valuation x ^ n < W.valuation y := by
  have := mulArchimedean_valueGroup_of_isCoatom W hr
  have hy0 : 0 < W.valuation y := W.valuation.pos_iff.mpr hy
  rcases eq_or_ne (W.valuation x) 0 with h0 | h0
  · exact ⟨1, by rwa [pow_one, h0]⟩
  have hx0 : 0 < W.valuation x := zero_lt_iff.mpr h0
  obtain ⟨n, hn⟩ := MulArchimedean.arch (W.valuation y)⁻¹ (one_lt_inv₀ hx0 |>.mpr hx)
  refine ⟨n + 1, ?_⟩
  rw [inv_pow, inv_le_inv₀ hy0 (pow_pos hx0 n)] at hn
  calc W.valuation x ^ (n + 1) < W.valuation x ^ n :=
        pow_lt_pow_right_of_lt_one₀ hx0 hx n.lt_succ_self
    _ ≤ W.valuation y := hn

/-- For point transfer in *The p-adic section conjecture*, §3 (`lem:point-transfer`),
weak approximation separates one equivalence class of absolute values from all the others.
Several conjugates may induce equivalent absolute values. -/
theorem exists_absoluteValue_separator {L ι : Type*} [Field L] [Finite ι]
    (v : ι → AbsoluteValue L ℝ) (h : ∀ i, (v i).IsNontrivial) (i : ι) :
    ∃ a : L, (∀ j, (v j).IsEquiv (v i) → v j a < 1) ∧
      (∀ j, ¬(v j).IsEquiv (v i) → 1 < v j a) := by
  let s := Setoid.comap v inferInstance
  let w : Quotient s → AbsoluteValue L ℝ := fun q ↦ v q.out
  have hw : Pairwise fun p q ↦ ¬(w p).IsEquiv (w q) := by
    intro p q hpq he
    exact hpq (Quotient.out_equiv_out.mp he)
  have hrep (j : ι) : (w (Quotient.mk s j)).IsEquiv (v j) :=
    Quotient.mk_out (s := s) j
  obtain ⟨x, hx, hx'⟩ := AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv
    (v := w) (fun q ↦ h q.out) hw (Quotient.mk s i)
  have hi := (hrep i).one_lt_iff.mp hx
  have hx₀ := (v i).pos_iff.mp (zero_lt_one.trans hi)
  refine ⟨x⁻¹, ?_, ?_⟩
  · intro j hj
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (hj.one_lt_iff.mpr hi)
  · intro j hj
    rw [map_inv₀]
    apply (one_lt_inv₀ ((v j).pos hx₀)).mpr
    exact (hrep j).lt_one_iff.mp (hx' (Quotient.mk s j) fun he ↦ hj (Quotient.exact he))

open Filter Topology in
/-- For the completion in *The p-adic section conjecture*, §3 (`lem:point-transfer`)
and §4 (`prop:first-stage`), a sequence whose conjugates tend to one on the class
of the chosen absolute value and to zero elsewhere. -/
theorem exists_conjugate_cutoff {K L M : Type} [Field K] [Field L] [NormedField M]
    [Algebra K L] [FiniteDimensional K L] (j : L →+* M) (hn : ∃ u : L, 1 < ‖j u‖) :
    ∃ (S : Finset (Gal(L / K))) (b : ℕ → L), S.Nonempty ∧
      (∀ σ ∈ S, ∀ z : L, ‖j (σ z)‖ ≤ 1 ↔ ‖j z‖ ≤ 1) ∧
      (∀ σ ∈ S, Tendsto (fun n ↦ j (σ (b n))) atTop (𝓝 1)) ∧
      (∀ σ ∉ S, Tendsto (fun n ↦ j (σ (b n))) atTop (𝓝 0)) := by
  classical
  let v : Gal(L / K) → AbsoluteValue L ℝ := fun σ ↦
    (NormedField.toAbsoluteValue M).comp (j.comp σ.toRingHom).injective
  have hv (σ : Gal(L / K)) (z : L) : v σ z = ‖j (σ z)‖ := rfl
  have h (σ : Gal(L / K)) : (v σ).IsNontrivial := by
    obtain ⟨u, hu⟩ := hn
    have hu' : 1 < v σ (σ.symm u) := by rwa [hv, σ.apply_symm_apply]
    exact ⟨_, (v σ).pos_iff.mp (zero_lt_one.trans hu'), hu'.ne'⟩
  obtain ⟨a, hlt, hgt⟩ := exists_absoluteValue_separator v h 1
  let S := Finset.univ.filter fun σ ↦ (v σ).IsEquiv (v 1)
  have hS (σ : Gal(L / K)) : σ ∈ S ↔ (v σ).IsEquiv (v 1) := by simp [S]
  refine ⟨S, fun n ↦ 1 / (1 + a ^ n), ⟨1, (hS 1).mpr .rfl⟩, ?_, ?_, ?_⟩
  · intro σ hσ z
    exact ((hS σ).mp hσ).le_one_iff (x := z)
  · intro σ hσ
    have ht : Tendsto (fun n : ℕ ↦ v σ (1 / (1 + a ^ n) - 1)) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp
        (WithAbs.tendsto_one_div_one_add_pow_nhds_one (hlt σ ((hS σ).mp hσ)))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [hv, map_sub, map_one] using ht
  · intro σ hσ
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (AbsoluteValue.tendsto_div_one_add_pow_nhds_zero (hgt σ (mt (hS σ).mpr hσ)))

open Filter Topology in
/-- For point transfer in *The p-adic section conjecture*, §3 (`lem:point-transfer`)
and §4 (`prop:first-stage`), an element fixed by all automorphisms preserving the
closed unit ball is a limit of base field elements. The trace is divided by the
number of conjugates on which the cutoff tends to one. -/
theorem exists_trace_approximation {K L M : Type} [Field K] [Field L] [NormedField M] [CharZero M]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (j : L →+* M) (hn : ∃ u : L, 1 < ‖j u‖) (x : L)
    (hx : ∀ σ : Gal(L / K), (∀ z : L, ‖j (σ z)‖ ≤ 1 ↔ ‖j z‖ ≤ 1) → σ x = x) :
    ∃ y : ℕ → K, Tendsto (fun n ↦ j (algebraMap K L (y n))) atTop (𝓝 (j x)) := by
  classical
  obtain ⟨S, b, hS, hpres, hone, hzero⟩ := exists_conjugate_cutoff (K := K) j hn
  refine ⟨fun n ↦ Algebra.trace K L (b n * x) / S.card, ?_⟩
  have hterm (σ : Gal(L / K)) :
      Tendsto (fun n ↦ j (σ (b n)) * j (σ x)) atTop (𝓝 (if σ ∈ S then j x else 0)) := by
    by_cases hσ : σ ∈ S
    · simpa only [ite_eq_left hσ, hx σ (hpres σ hσ), one_mul] using
        (hone σ hσ).mul_const (j (σ x))
    · simpa only [ite_eq_right hσ, zero_mul] using (hzero σ hσ).mul_const (j (σ x))
  have hsum := tendsto_finsetSum Finset.univ fun σ _ ↦ hterm σ
  rw [Fintype.sum_extend_by_zero S (fun _ ↦ j x), Finset.sum_const, nsmul_eq_mul] at hsum
  have hd : (S.card : M) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
  simpa only [map_div₀, map_natCast, trace_eq_sum_automorphisms, map_sum, map_mul,
    mul_div_cancel_left₀ _ hd] using hsum.div_const (S.card : M)

open scoped Pointwise

open _root_.ValuationSubring in
/-- For point transfer in *The p-adic section conjecture*, §3 (`lem:point-transfer`),
an automorphism preserving the restricted valuation ring lifts to the decomposition
group of the chosen prolongation. -/
private theorem exists_decomposition_lift_of_intermediateField {K M : Type}
    [Field K] [CharZero K] [Field M] [Algebra K M] [IsAlgClosure K M]
    (W : ValuationSubring M) (L : IntermediateField K M) (τ : Gal(L / K))
    (hτ : ∀ z : L, algebraMap L M (τ z) ∈ W ↔ algebraMap L M z ∈ W) :
    ∃ σ : Gal(M / K), σ • W = W ∧ ∀ z : L, σ (algebraMap L M z) = algebraMap L M (τ z) := by
  let σ := τ.liftNormal M
  have hσ (z : L) : σ (algebraMap L M z) = algebraMap L M (τ z) :=
    τ.liftNormal_commutes M z
  have he : (σ⁻¹ • W).comap (algebraMap L M) = W.comap (algebraMap L M) := by
    ext z
    rw [mem_comap, mem_inv_pointwise_smul_iff, AlgEquiv.smul_def, hσ, mem_comap]
    exact hτ z
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : IsAlgClosure L M :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) L⟩
  obtain ⟨δ, hδ⟩ := exists_smul_eq_of_eq_comap W (σ⁻¹ • W) he.symm
  refine ⟨σ * δ.restrictScalars K, ?_, ?_⟩
  · rw [mul_smul]
    change σ • (δ • W) = W
    rw [hδ, smul_inv_smul]
  · intro z
    change σ (δ (algebraMap L M z)) = algebraMap L M (τ z)
    rw [δ.commutes, hσ]

/-- For point transfer in *The p-adic section conjecture*, §3 (`lem:point-transfer`)
and §4 (`prop:first-stage`), every element fixed by the decomposition group of a
rank-one valuation nontrivial on the base lies in the closure of the base field. -/
theorem mem_closure_of_decomposition_fixed {K M : Type} [Field K] [CharZero K] [Field M]
    [Algebra K M] [IsAlgClosure K M] (W : ValuationSubring M) (hr : IsCoatom W)
    (hn : ∃ u : K, algebraMap K M u ∉ W) (x : M)
    (hx : ∀ σ : Gal(M / K), σ • W = W → σ x = x) :
    letI := Valued.mk' W.valuation
    x ∈ closure (Set.range (algebraMap K M)) := by
  let := Valued.mk' W.valuation
  obtain ⟨hrank⟩ := rankOne_of_isCoatom W hr
  let := Valued.toNormedField M W.ValueGroup
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have hball (z : M) : ‖z‖ ≤ 1 ↔ z ∈ W :=
    Valued.toNormedField.norm_le_one_iff.trans (W.valuation_le_one_iff z)
  let L := FiniteGaloisIntermediateField.adjoin K {x}
  let xL : L := ⟨x, FiniteGaloisIntermediateField.subset_adjoin K {x} rfl⟩
  have hnL : ∃ u : L, 1 < ‖algebraMap L M u‖ := by
    obtain ⟨u, hu⟩ := hn
    refine ⟨algebraMap K L u, ?_⟩
    rwa [← IsScalarTower.algebraMap_apply K L M, ← not_le, hball]
  have hfix (τ : Gal(L / K))
      (hτ : ∀ z : L, ‖algebraMap L M (τ z)‖ ≤ 1 ↔ ‖algebraMap L M z‖ ≤ 1) :
      τ xL = xL := by
    obtain ⟨σ, hσ, hlift⟩ := exists_decomposition_lift_of_intermediateField W
      L.toIntermediateField τ (by simpa only [hball] using hτ)
    apply (algebraMap L M).injective
    rw [← hlift]
    exact hx σ hσ
  obtain ⟨y, hy⟩ := exists_trace_approximation (K := K) (algebraMap L M) hnL xL hfix
  exact mem_closure_of_tendsto hy (Filter.Eventually.of_forall fun n ↦
    ⟨y n, IsScalarTower.algebraMap_apply K L M (y n)⟩)

end SectionConjecture.Phase2
