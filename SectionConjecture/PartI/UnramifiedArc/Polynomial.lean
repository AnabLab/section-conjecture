import SectionConjecture.PartI.UnramifiedArc.Integers
import Mathlib.RingTheory.Trace.Basic
import SectionConjecture.PartI.DifferentTower
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import SectionConjecture.Foundations.IntSubringDVR

/-!
# The minimal polynomial of a uniformizer and its trace dual

Draft §2, proof of Lemma 2.5 (`intnorms.tex`, lines 365–416).
-/

noncomputable section

namespace SectionConjecture.LocalCover

open CpExt
open scoped IntermediateField

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]
  (E L : IntermediateField k ℂ_[p]) [Algebra E L]

/-- Spanning the ring of integers by the first `e` powers of a uniformizer gives
a primitive element of degree at most `e`. -/
theorem adjoin_eq_top_and_natDegree_le_of_span [FiniteDimensional E L] (π : L) (e : ℕ)
    (hspan : ∀ y : intSubring p L, ∃ c : Fin e → intSubring p E,
      ∑ i, algebraMap E L (c i : E) * π ^ (i : ℕ) = (y : L)) :
    E⟮π⟯ = ⊤ ∧ (minpoly E π).natDegree ≤ e := by
  let f : (Fin e → E) →ₗ[E] L :=
    ∑ i, (LinearMap.proj i : (Fin e → E) →ₗ[E] E).smulRight (π ^ (i : ℕ))
  have hf (c : Fin e → E) : f c = ∑ i, algebraMap E L (c i) * π ^ (i : ℕ) := by
    simp only [f, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Algebra.smul_def]
  have hs : Function.Surjective f := by
    intro x
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖(x : ℂ_[p])‖ hp
    have hx : (p : L) ^ m * x ∈ intSubring p L := by
      rw [mem_intSubring_iff]
      push_cast
      rw [norm_mul, norm_pow, norm_natCast_p, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
      exact hm.le
    obtain ⟨c, hc⟩ := hspan ⟨_, hx⟩
    refine ⟨((p : E) ^ m)⁻¹ • (fun i ↦ (c i : E)), ?_⟩
    rw [map_smul, hf, hc, Algebra.smul_def, map_inv₀, map_pow, map_natCast]
    exact inv_mul_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) x
  have hg : E⟮π⟯ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨c, rfl⟩ := hs x
    rw [hf]
    exact sum_mem fun i _ ↦ IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.pow_mem _ (IntermediateField.mem_adjoin_simple_self E π) (i : ℕ))
  let pb := PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite E π) hg
  have hdim : pb.dim = (minpoly E π).natDegree := PowerBasis.ofAdjoinSimpleEqTop_dim _ _
  refine ⟨hg, ?_⟩
  rw [← hdim, ← pb.finrank]
  simpa only [Module.finrank_pi, Fintype.card_fin] using LinearMap.finrank_le_finrank_of_surjective hs

end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover

open CpExt Polynomial
open scoped IntermediateField

variable {p : ℕ} [Fact p.Prime]

private theorem norm_multiset_prod_eq_pow_card (s : Multiset ℂ_[p]) (r : ℝ)
    (h : ∀ a ∈ s, ‖a‖ = r) : ‖s.prod‖ = r ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, h a (Multiset.mem_cons_self _ _),
      ih (fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)), Multiset.card_cons, pow_succ']

private theorem norm_multiset_sum_lt_one (s : Multiset ℂ_[p])
    (h : ∀ a ∈ s, ‖a‖ < 1) : ‖s.sum‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Multiset.mem_cons_self _ _))
        (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)))

/-- For a generator of a finite extension whose image has norm less than one, the nonleading
coefficients of its minimal polynomial have norm less than one. The norm of the constant
coefficient is the product of the equal norms of the roots. -/
theorem minpoly_coeff_norm_of_norm_lt_one (p : ℕ) [Fact p.Prime] {E L : Type}
    [Field E] [Field L] [Algebra ℚ_[p] E] [Algebra ℚ_[p] L] [Algebra E L]
    [IsScalarTower ℚ_[p] E L] [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] L]
    [FiniteDimensional E L] (ι : E →ₐ[ℚ_[p]] ℂ_[p]) (j : L →ₐ[ℚ_[p]] ℂ_[p]) (π : L)
    (hgen : E⟮π⟯ = ⊤) (hπ : ‖j π‖ < 1) :
    let P := (minpoly E π).map ι.toRingHom
    (∀ i < P.natDegree, ‖P.coeff i‖ < 1) ∧ ‖P.coeff 0‖ = ‖j π‖ ^ P.natDegree := by
  intro P
  let : Algebra E ℂ_[p] := ι.toRingHom.toAlgebra
  let : IsScalarTower ℚ_[p] E ℂ_[p] := IsScalarTower.of_algHom ι
  have hint : IsIntegral E π := IsIntegral.of_finite E π
  have hm : Monic P := (minpoly.monic hint).map ι.toRingHom
  have hsplit : Splits P := IsAlgClosed.splits P
  let B := PowerBasis.ofAdjoinSimpleEqTop hint hgen
  have hB : B.gen = π := PowerBasis.ofAdjoinSimpleEqTop_gen hint hgen
  have hroot (z : ℂ_[p]) (hz : z ∈ P.roots) : ‖z‖ = ‖j π‖ := by
    have hz' : aeval z (minpoly E B.gen) = 0 := by
      rw [hB, ← eval_map_algebraMap]
      exact (mem_roots hm.ne_zero).mp hz
    let ψ := B.lift z hz'
    have hψ : ψ π = z := by
      rw [← hB]
      exact B.lift_gen z hz'
    rw [← hψ]
    exact norm_algHom_eq (ψ.restrictScalars ℚ_[p]) j π
  constructor
  · intro i hi
    rw [coeff_eq_esymm_roots_of_splits hsplit hi.le, hm.leadingCoeff, one_mul, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul, Multiset.esymm]
    apply norm_multiset_sum_lt_one
    intro b hb
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hb
    obtain ⟨hs, hc⟩ := Multiset.mem_powersetCard.mp ht
    rw [norm_multiset_prod_eq_pow_card t ‖j π‖
      (fun z hz ↦ hroot z (Multiset.mem_of_le hs hz)), hc]
    exact pow_lt_one₀ (norm_nonneg _) hπ (Nat.sub_ne_zero_of_lt hi)
  · rw [hsplit.coeff_zero_eq_prod_roots_of_monic hm, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, norm_multiset_prod_eq_pow_card _ ‖j π‖ hroot,
      hsplit.natDegree_eq_card_roots]

end SectionConjecture.LocalCover

open scoped IntermediateField

namespace SectionConjecture.LocalCover

/-- For a simple extension, the reciprocal of the minimal polynomial's derivative at the
generator is trace-dual to the last element of the power basis (draft §2, `intnorms.tex`
l.309–319). -/
theorem trace_pow_div_aeval_minpoly_derivative {E L : Type} [Field E] [CharZero E]
    [Field L] [Algebra E L] [FiniteDimensional E L] (π : L) (hgen : E⟮π⟯ = ⊤)
    (i : ℕ) (hi : i < (minpoly E π).natDegree) :
    Algebra.trace E L (π ^ i / Polynomial.aeval π (minpoly E π).derivative) =
      if i + 1 = (minpoly E π).natDegree then 1 else 0 := by
  have hπ : IsIntegral E π := IsIntegral.of_finite E π
  let pb := PowerBasis.ofAdjoinSimpleEqTop hπ hgen
  have hgen' : pb.gen = π := PowerBasis.ofAdjoinSimpleEqTop_gen hπ hgen
  have hdim : pb.dim = (minpoly E π).natDegree := PowerBasis.ofAdjoinSimpleEqTop_dim hπ hgen
  have hlast : (minpolyDiv E π).natDegree + 1 = pb.dim := (natDegree_minpolyDiv_succ hπ).trans hdim.symm
  let j : Fin pb.dim := ⟨(minpolyDiv E π).natDegree, by omega⟩
  let k : Fin pb.dim := ⟨i, hdim.symm ▸ hi⟩
  have hdual : pb.basis.traceDual j = (Polynomial.aeval π (minpoly E π).derivative)⁻¹ := by
    rw [Module.Basis.traceDual_powerBasis_eq, hgen']
    change (minpolyDiv E π).leadingCoeff / _ = _
    rw [(minpolyDiv_monic hπ).leadingCoeff, one_div]
  have hbasis : pb.basis k = π ^ i := by rw [pb.basis_eq_pow, hgen']
  have hidx : k = j ↔ i + 1 = (minpoly E π).natDegree := by
    rw [Fin.ext_iff]
    change i = (minpolyDiv E π).natDegree ↔ _
    omega
  have htrace := pb.basis.trace_mul_traceDual k j
  rw [hbasis, hdual, ← div_eq_mul_inv, if_congr hidx rfl rfl] at htrace
  exact htrace

end SectionConjecture.LocalCover

open scoped IntermediateField

namespace SectionConjecture.LocalCover

open CpExt Polynomial

/-- An integral power basis bounds the norm of the minimal polynomial's derivative from below
by the normalized different (draft §2, `intnorms.tex` l.314–320). -/
theorem rpow_neg_le_norm_aeval_minpoly_derivative (p : ℕ) [Fact p.Prime]
    {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]]
    [IsScalarTower ℚ_[p] k ℂ_[p]] (E L : IntermediateField k ℂ_[p])
    [Algebra E L] [IsScalarTower k E L] [IsScalarTower E L ℂ_[p]]
    [FiniteDimensional k E] [FiniteDimensional k L] [FiniteDimensional E L]
    (π : L) (hgen : E⟮π⟯ = ⊤)
    (hspan : ∀ y : intSubring p L, ∃ c : Fin (minpoly E π).natDegree → intSubring p E,
      ∑ i, algebraMap E L (c i : E) * π ^ (i : ℕ) = (y : L))
    (H : ℝ) (hH : different p k L ≤ H) :
    (p : ℝ) ^ (-H) ≤ ‖((aeval π (minpoly E π).derivative : L) : ℂ_[p])‖ := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  have : IsScalarTower ℚ_[p] E ℂ_[p] := IsScalarTower.to₁₃₄ ℚ_[p] k E ℂ_[p]
  have : FiniteDimensional ℚ_[p] E := Module.Finite.trans k E
  let τ := IsScalarTower.toAlgHom ℚ_[p] k ℂ_[p]
  let ε := E.val.restrictScalars ℚ_[p]
  let D : L := aeval π (minpoly E π).derivative
  have hD : D ≠ 0 :=
    (Algebra.IsSeparable.isSeparable E π).aeval_derivative_ne_zero (minpoly.aeval E π)
  have hdeg : 0 < (minpoly E π).natDegree := minpoly.natDegree_pos (IsIntegral.of_finite E π)
  let j : Fin (minpoly E π).natDegree := ⟨(minpoly E π).natDegree - 1, by omega⟩
  have hj (i : Fin (minpoly E π).natDegree) :
      (i : ℕ) + 1 = (minpoly E π).natDegree ↔ i = j := by
    rw [Fin.ext_iff]
    change _ ↔ (i : ℕ) = (minpoly E π).natDegree - 1
    omega
  have htrace (y : L) (hy : ‖(y : ℂ_[p])‖ ≤ 1) :
      ‖algebraMap k ℂ_[p] (Algebra.trace k L (D⁻¹ * y))‖ ≤ 1 := by
    obtain ⟨c, hc⟩ := hspan ⟨y, mem_intSubring_iff.mpr hy⟩
    change ∑ i, algebraMap E L (c i : E) * π ^ (i : ℕ) = y at hc
    have hsum : D⁻¹ * y = ∑ i, algebraMap E L (c i : E) * (π ^ (i : ℕ) / D) := by
      rw [← hc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [div_eq_mul_inv]
      ac_rfl
    have htr : Algebra.trace E L (D⁻¹ * y) = (c j : E) := by
      rw [hsum, map_sum]
      simp_rw [LinearMap.map_algebraMap_mul, D,
        trace_pow_div_aeval_minpoly_derivative π hgen _ (Fin.isLt _), hj, mul_ite, mul_one, mul_zero]
      simp
    rw [← Algebra.trace_trace (S := E), htr]
    exact (norm_trace_le τ ε _).trans (mem_intSubring_iff.mp (c j).2)
  have hbound := norm_le_rpow_of_different_le p L D⁻¹ htrace hH
  rw [IntermediateField.coe_inv, norm_inv] at hbound
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hDpos : 0 < ‖(D : ℂ_[p])‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hD)
  rw [Real.rpow_neg hp.le]
  exact (inv_le_comm₀ hDpos (Real.rpow_pos_of_pos hp H)).mp hbound

end SectionConjecture.LocalCover
