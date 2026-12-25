import SectionConjecture.Foundations.IntSubringDVR
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Analysis.Normed.Group.InfiniteSum
import SectionConjecture.PartI.UnramifiedArc.Integers
import SectionConjecture.PartI.EisensteinExpansion
import SectionConjecture.PartI.UnramifiedArc.Polynomial
import SectionConjecture.PartI.UnramifiedArc.Series
import SectionConjecture.PartI.UnramifiedArc.Residue
import SectionConjecture.PartI.UnramifiedArc.WittLift

/-!
# Eisenstein estimates at a uniformizer

Draft §2, proof of Lemma 2.5 (`intnorms.tex`, lines 365–416).
-/

namespace SectionConjecture.LocalCover

open CpExt Filter Topology

/-- An integral series evaluation at a variable of norm less than one is the sum of its
evaluated monomials. Mapping the tail after truncation in degree `n` gives a multiple of the
`n`th power of the image of the variable, with integral quotient. -/
theorem hasSum_of_eval_intSubring (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [Algebra k ℂ_[p]] (E : IntermediateField k ℂ_[p])
    (v : PowerSeries (intSubring p E) →+* PadicComplexInt p)
    (hC : ∀ b : intSubring p E, (v (PowerSeries.C b) : ℂ_[p]) = ((b : E) : ℂ_[p]))
    (h : ‖(v PowerSeries.X : ℂ_[p])‖ < 1) (g : PowerSeries (intSubring p E)) :
    HasSum (fun i ↦ (((PowerSeries.coeff i g : intSubring p E) : E) : ℂ_[p]) *
      (v PowerSeries.X : ℂ_[p]) ^ i) (v g : ℂ_[p]) := by
  let w := (PadicComplexInt p).subtype.comp v
  let ι := (E.val : E →+* ℂ_[p]).comp (intSubring p E).subtype
  have hwC : w.comp PowerSeries.C = ι := RingHom.ext hC
  change HasSum (fun i ↦ ι (PowerSeries.coeff i g) * w PowerSeries.X ^ i) (w g)
  have hsum (n : ℕ) : w (PowerSeries.trunc n g) =
      ∑ i ∈ Finset.range n, ι (PowerSeries.coeff i g) * w PowerSeries.X ^ i := by
    rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.hom_eval₂, hwC,
      PowerSeries.eval₂_trunc_eq_sum_range]
  have hnorm (a : PowerSeries (intSubring p E)) : ‖w a‖ ≤ 1 :=
    mem_padicComplexInt_iff.mp (v a).property
  have hmajorant :
      Summable (fun i : ℕ ↦ ‖ι (PowerSeries.coeff i g) * w PowerSeries.X ^ i‖) := by
    apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _
      (summable_geometric_of_lt_one (norm_nonneg (w PowerSeries.X)) h)
    intro i
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) <|
      mem_intSubring_iff.mp (PowerSeries.coeff i g).property
  apply (hasSum_iff_tendsto_nat_of_summable_norm hmajorant).mpr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (w PowerSeries.X)) h)
  have hsplit := congrArg w (PowerSeries.eq_X_pow_mul_shift_add_trunc n g)
  rw [map_add, map_mul, map_pow] at hsplit
  rw [← hsum, norm_sub_rev, sub_eq_iff_eq_add.mpr hsplit, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (hnorm _)

end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover

open CpExt Polynomial PartI.EisensteinExpansion

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- The Eisenstein polynomial of a uniformizer in the proof of Lemma 2.5, with a bound
on the different (draft §2, lines 317–335 and 365–383). -/
structure IsEisensteinParameter (E : IntermediateField k ℂ_[p]) (P : ℂ_[p][X])
    (π : ℂ_[p]) (H : ℝ) : Prop where
  monic : P.Monic
  positive : 1 ≤ P.natDegree
  integral : ∀ i, P.coeff i ∈ E
  lower : ∀ i < P.natDegree, ‖P.coeff i‖ < 1
  constant : ‖P.coeff 0‖ = (p : ℝ)⁻¹
  root : P.eval π = 0
  deriv : (p : ℝ) ^ (-H) ≤ ‖P.derivative.eval π‖

/-- The evaluation of the `e`-th power of the parameter has norm `1/p`. -/
theorem IsEisensteinParameter.norm_pow [Algebra ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]]
    {E : IntermediateField k ℂ_[p]} {P : ℂ_[p][X]}
    {π : ℂ_[p]} {H : ℝ} (h : IsEisensteinParameter p E P π H)
    (hE : ∀ x ∈ E, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m) :
    ‖π‖ ^ P.natDegree = (p : ℝ)⁻¹ := by
  apply norm_root_pow h.monic h.positive _ h.constant h.root
  intro i hi
  exact norm_le_inv_of_lt_one (L₀ := E.restrictScalars ℚ_[p]) hE (h.integral i) (h.lower i hi)

variable [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- The uniform estimate in Lemma 2.4 for an integral power series whose value at the
chosen parameter vanishes. The threshold is independent of the extension and the series. -/
theorem exists_eisenstein_coeff_bound (H : ℝ) (N : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ E : IntermediateField k ℂ_[p], FiniteDimensional k E →
      (∀ x ∈ E, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m) →
      ∀ v : PowerSeries (CpExt.intSubring p E) →+* PadicComplexInt p,
        (∀ b : CpExt.intSubring p E, (v (PowerSeries.C b) : ℂ_[p]) = ((b : E) : ℂ_[p])) →
      ∀ P : ℂ_[p][X], IsEisensteinParameter p E P (v PowerSeries.X : ℂ_[p]) H →
      ∀ G : PowerSeries (CpExt.intSubring p E), v G = 0 →
        (∀ j : ℕ, (p : CpExt.intSubring p E) ^ n ∣
          ((j + 1 : ℕ) : CpExt.intSubring p E) * PowerSeries.coeff (j + 1) G) →
        ∀ i < N * P.natDegree, (p : CpExt.intSubring p E) ^ 2 ∣ PowerSeries.coeff i G := by
  obtain ⟨n₀, h⟩ := PartI.eisenstein_expansion p H 2 N
  refine ⟨n₀, fun n hn E hfin hE v hC P hP G hzero hd i hi ↦ ?_⟩
  have : IsScalarTower ℚ_[p] k E := ⟨fun a b x ↦ Subtype.ext (smul_assoc a b (x : ℂ_[p]))⟩
  have : FiniteDimensional ℚ_[p] E := Module.Finite.trans k E
  have hfin' : FiniteDimensional ℚ_[p] (E.restrictScalars ℚ_[p]) := this
  have hv : ‖(v PowerSeries.X : ℂ_[p])‖ < 1 := by
    by_contra! hle
    have hu := one_le_pow₀ hle (n := P.natDegree)
    rw [hP.norm_pow p hE] at hu
    exact (inv_lt_one_of_one_lt₀ (show (1 : ℝ) < p by
      exact_mod_cast (Fact.out : p.Prime).one_lt)).not_ge hu
  rw [← norm_le_zpow_iff_dvd_intSubring]
  refine h n hn (E.restrictScalars ℚ_[p]) hfin' hE P _ hP.monic hP.positive
    hP.integral hP.lower hP.constant hP.root hP.deriv
    (fun j ↦ (((PowerSeries.coeff j G : CpExt.intSubring p E) : E) : ℂ_[p]))
    (fun j ↦ ⟨((PowerSeries.coeff j G : CpExt.intSubring p E) : E).2, mem_intSubring_iff.mp (PowerSeries.coeff j G).2⟩)
    ?_ ?_ i hi
  · simpa only [hzero, ZeroMemClass.coe_zero] using hasSum_of_eval_intSubring p E v hC hv G
  · intro j
    have h' := (norm_le_zpow_iff_dvd_intSubring p E _ n).mpr (hd j)
    let ι := (E.val : E →+* ℂ_[p]).comp (CpExt.intSubring p E).subtype
    change ‖ι (((j + 1 : ℕ) : CpExt.intSubring p E) * PowerSeries.coeff (j + 1) G)‖ ≤ _ at h'
    rw [map_mul, map_natCast] at h'
    exact h'

end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover

open CpExt Polynomial
open scoped IntermediateField

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
  (E L : IntermediateField k ℂ_[p]) [Algebra E L] [IsScalarTower k E L] [IsScalarTower E L ℂ_[p]]
  [FiniteDimensional k E] [FiniteDimensional k L] [FiniteDimensional E L]

/-- Recover the Eisenstein polynomial and its derivative bound from an integral spanning
family of powers and the normalized absolute value of the parameter. Its degree is at most
`e` by spanning, and at least `e` by the absolute value of the constant coefficient. -/
theorem exists_isEisensteinParameter
    (hE : ∀ x ∈ E, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m)
    (π : L) (e : ℕ) (he : 0 < e) (hπ : ‖(π : ℂ_[p])‖ ^ e = (p : ℝ)⁻¹)
    (hspan : ∀ y : intSubring p L, ∃ c : Fin e → intSubring p E,
      ∑ i, algebraMap E L (c i : E) * π ^ (i : ℕ) = (y : L))
    (H : ℝ) (hH : different p k L ≤ H) :
    ∃ P : ℂ_[p][X], IsEisensteinParameter p E P (π : ℂ_[p]) H := by
  have : IsScalarTower ℚ_[p] k E := ⟨fun a b x ↦ Subtype.ext (smul_assoc a b (x : ℂ_[p]))⟩
  have : IsScalarTower ℚ_[p] k L := ⟨fun a b x ↦ Subtype.ext (smul_assoc a b (x : ℂ_[p]))⟩
  have : IsScalarTower ℚ_[p] E L := IsScalarTower.to₁₃₄ ℚ_[p] k E L
  have : FiniteDimensional ℚ_[p] E := Module.Finite.trans k E
  have : FiniteDimensional ℚ_[p] L := Module.Finite.trans k L
  obtain ⟨hgen, hle⟩ := adjoin_eq_top_and_natDegree_le_of_span p E L π e hspan
  let P := (minpoly E π).map (algebraMap E ℂ_[p])
  have hd : P.natDegree = (minpoly E π).natDegree := natDegree_map _
  have hpos : 1 ≤ P.natDegree := hd.symm ▸ minpoly.natDegree_pos (IsIntegral.of_finite E π)
  have hc (i : ℕ) : P.coeff i ∈ E := by
    unfold P
    rw [coeff_map]
    exact ((minpoly E π).coeff i).2
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlt : ‖(π : ℂ_[p])‖ < 1 := by
    by_contra! h
    exact (inv_lt_one_of_one_lt₀ hp).not_ge ((one_le_pow₀ h (n := e)).trans_eq hπ)
  obtain ⟨hcoeff, hconst⟩ := minpoly_coeff_norm_of_norm_lt_one p
    (E.val.restrictScalars ℚ_[p]) (L.val.restrictScalars ℚ_[p]) π hgen hlt
  change ∀ i < P.natDegree, ‖P.coeff i‖ < 1 at hcoeff
  change ‖P.coeff 0‖ = ‖(π : ℂ_[p])‖ ^ P.natDegree at hconst
  have hle' := PartI.EisensteinExpansion.norm_le_inv_of_lt_one
    (L₀ := E.restrictScalars ℚ_[p]) hE (hc 0) (hcoeff 0 hpos)
  have hdeg : (minpoly E π).natDegree = e := by
    apply le_antisymm hle
    by_contra! h
    rw [hconst, hd, ← hπ] at hle'
    have hne : ‖(π : ℂ_[p])‖ ≠ 0 := by
      intro hz
      rw [hz, zero_pow he.ne'] at hπ
      exact (by positivity : 0 < (p : ℝ)⁻¹).ne hπ
    exact (pow_lt_pow_right_of_lt_one₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) hlt h).not_ge hle'
  refine ⟨P, (minpoly.monic (IsIntegral.of_finite E π)).map _, hpos, hc, hcoeff,
    by rw [hconst, hd, hdeg, hπ], ?_, ?_⟩
  · dsimp only [P]
    rw [eval_map_algebraMap]
    change aeval (IsScalarTower.toAlgHom E L ℂ_[p] π) _ = _
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  · have hs : ∀ y : intSubring p L, ∃ c : Fin (minpoly E π).natDegree → intSubring p E,
        ∑ i, algebraMap E L (c i : E) * π ^ (i : ℕ) = (y : L) := by
      rw [hdeg]
      exact hspan
    dsimp only [P]
    rw [derivative_map, eval_map_algebraMap]
    change _ ≤ ‖aeval (IsScalarTower.toAlgHom E L ℂ_[p] π) _‖
    rw [aeval_algHom_apply]
    exact rpow_neg_le_norm_aeval_minpoly_derivative p E L π hgen hs H hH

end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover

open CpExt IsLocalRing
open scoped Polynomial

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

private theorem complete_p (E : IntermediateField k ℂ_[p]) (hE : FiniteDimensional k E) :
    IsAdicComplete (Ideal.span {(p : intSubring p E)}) (intSubring p E) := by
  simpa only [zero_add, pow_one] using
    isAdicComplete_intSubring p E (isClosed_of_finiteDimensional p E hE) 0

/-- The arithmetic data used in Lemma 2.5. Evaluation at a uniformizer is surjective
on integers and the source is complete at the kernel. Its Eisenstein polynomial
has the derivative bound needed for Lemma 2.4 (draft §2, lines 317–335 and 365–383). -/
theorem exists_uniformizer_eval
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (L : IntermediateField k ℂ_[p]) (hL : FiniteDimensional k L) (H : ℝ)
    (hH : different p k L ≤ H) :
    let E := maxUnramified p k L
    FiniteDimensional k E ∧ (∀ x ∈ E, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m) ∧
    ∃ (v : PowerSeries (intSubring p E) →+* intSubring p L) (P : ℂ_[p][X]),
      Function.Surjective v ∧ IsAdicComplete (RingHom.ker v) (PowerSeries (intSubring p E)) ∧
      (∀ a : intSubring p E, ((v (PowerSeries.C a) : L) : ℂ_[p]) = ((a : E) : ℂ_[p])) ∧
      IsEisensteinParameter p E P ((v PowerSeries.X : L) : ℂ_[p]) H := by
  intro E
  have hEL : E ≤ L := IntermediateField.adjoin_le_iff.mpr Set.inter_subset_left
  let j := IntermediateField.inclusion hEL
  have hfin : FiniteDimensional k E := FiniteDimensional.of_injective j.toLinearMap j.injective
  let : Algebra E L := j.toAlgebra
  have : IsScalarTower k E L := IsScalarTower.of_algHom j
  have : IsScalarTower E L ℂ_[p] := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional E L := FiniteDimensional.right k E L
  have hE : ∀ x ∈ E, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m :=
    fun x hx hx' ↦ exists_norm_eq_zpow p hk (maxUnramified_le_unramifiedCompletion p L hx) hx'
  refine ⟨hfin, hE, ?_⟩
  have := henselianLocalRing_intSubring p L hL
  obtain ⟨f, hf, hs⟩ := exists_surjective_residue_maxUnramified p L
  obtain ⟨π, e, he, hm, hπ, hc⟩ := exists_uniformizer_intSubring p hk L hL
  rw [hm] at hs
  obtain ⟨v, hv, hC, hX⟩ := exists_surjective_powerSeries_eval f π hs
  have hdiv : (p : intSubring p L) ∣ π ^ e := by
    rw [← pow_one (p : intSubring p L), ← norm_le_zpow_iff_dvd_intSubring]
    push_cast
    rw [norm_pow, hπ, zpow_neg, zpow_one]
  have := complete_p p E hfin
  have := complete_p p L hL
  have hspan (y : intSubring p L) : ∃ c : Fin e → intSubring p E,
      ∑ i, algebraMap E L (c i : E) * (π : L) ^ (i : ℕ) = (y : L) := by
    obtain ⟨c, h⟩ := exists_sum_uniformizer p f π e hdiv hs y
    refine ⟨c, ?_⟩
    have h' := congrArg (intSubring p L).subtype h
    rw [map_sum] at h'
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h'
    rw [map_mul, map_pow]
    exact congrArg (· * (π : L) ^ (i : ℕ)) (Subtype.ext (hf (c i)).symm)
  obtain ⟨P, hP⟩ := exists_isEisensteinParameter p E L hE (π : L) e he hπ hspan H hH
  refine ⟨v, P, hv, ?_, fun a ↦ ?_, by rw [hX]; exact hP⟩
  · have := isAdicComplete_maximalIdeal_intSubring p E hE (isClosed_of_finiteDimensional p E hfin)
    have := isDiscreteValuationRing_intSubring hk E
    exact isAdicComplete_powerSeries_of_ne_top _ (RingHom.ker_ne_top v)
  · rw [show v (PowerSeries.C a) = f a from RingHom.congr_fun hC a]
    exact hf a

end SectionConjecture.LocalCover
