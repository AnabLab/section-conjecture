import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.RingTheory.Nakayama

/-!
# Generators of a finite extension of discrete valuation rings

Let `S` be a discrete valuation ring, finite over a discrete valuation ring `A` with perfect
residue field, and suppose that `S` is henselian. Then `S` is the sum of the `A[α] ϖ ^ j`, `j < e`,
where `α` is a root of a monic polynomial over `A` with separable reduction, `ϖ` is a uniformizer
of `S` and `e` is the ramification index (`exists_span_pow_eq_top`).

This is part of the argument in J.-P. Serre, *Local Fields*, Springer GTM 67, 1979, Chapter III,
§6, Proposition 12: the `α ^ i ϖ ^ j` generate `S` modulo the maximal ideal of `A`, hence generate
`S` by Nakayama's lemma.
-/

namespace SectionConjecture.Standard.UnramifiedEisenstein

open Polynomial IsLocalRing

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

/-- If `S = A[α] + ϖ S`, then `S = ∑_{j < n} A[α] ϖ ^ j + ϖ ^ n S` for all `n`. -/
theorem exists_mem_span_pow_add {α ϖ : S}
    (h : ∀ x : S, ∃ a ∈ Algebra.adjoin A {α}, ∃ y, x = a + ϖ * y) (n : ℕ) (x : S) :
    ∃ m ∈ Submodule.span (Algebra.adjoin A {α}) ((fun j ↦ ϖ ^ j) '' Set.Iio n),
      ∃ y, x = m + ϖ ^ n * y := by
  induction n with
  | zero => exact ⟨0, zero_mem _, x, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm, y, rfl⟩ := ih
    obtain ⟨a, ha, z, rfl⟩ := h y
    refine ⟨m + (⟨a, ha⟩ : Algebra.adjoin A {α}) • ϖ ^ n, add_mem ?_ ?_, z, ?_⟩
    · exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio n.le_succ)) hm
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, n.lt_succ_self, rfl⟩)
    · rw [Algebra.smul_def]
      change _ = m + a * ϖ ^ n + _
      ring

/-- **Generators of a finite extension of discrete valuation rings.** Let `S` be a henselian
discrete valuation ring, finite over a discrete valuation ring `A` with perfect residue field.
Then there are a root `α ∈ S` of a monic `g ∈ A[X]` with separable reduction, and `ϖ ∈ S` with
`ϖ ^ e = π u` for some `e > 0`, a uniformizer `π` of `A` and a unit `u` of `S`, such that
`S = ∑_{j < e} A[α] ϖ ^ j`. -/
theorem exists_span_pow_eq_top [IsDomain A] [IsDiscreteValuationRing A]
    [PerfectField (ResidueField A)] [IsDomain S] [IsDiscreteValuationRing S]
    [HenselianLocalRing S] [Module.Finite A S] [FaithfulSMul A S] :
    ∃ (α ϖ : S) (g : A[X]) (e : ℕ) (π : A) (u : Sˣ),
      g.Monic ∧ (g.map (residue A)).Separable ∧ aeval α g = 0 ∧ 0 < e ∧ Irreducible π ∧
      ϖ ^ e = algebraMap A S π * u ∧
      Submodule.span (Algebra.adjoin A {α}) ((fun j ↦ ϖ ^ j) '' Set.Iio e) = ⊤ := by
  have hinj : Function.Injective (algebraMap A S) := FaithfulSMul.algebraMap_injective A S
  have : IsLocalHom (algebraMap A S) := inferInstance
  have : FiniteDimensional (ResidueField A) (ResidueField S) := inferInstance
  -- a primitive element of the residue extension
  obtain ⟨a, ha⟩ := Field.exists_primitive_element (ResidueField A) (ResidueField S)
  have hint : IsIntegral (ResidueField A) a := .of_finite _ _
  have hsep : (minpoly (ResidueField A) a).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  obtain ⟨g, hgmap, -, hg⟩ := lifts_and_degree_eq_and_monic
    (map_surjective _ residue_surjective (minpoly (ResidueField A) a)) (minpoly.monic hint)
  -- lifted to a root by Hensel's lemma
  have hcomp : (residue S).comp (algebraMap A S) =
      (algebraMap (ResidueField A) (ResidueField S)).comp (residue A) := rfl
  have h1 : aeval a (g.map (algebraMap A S)) = 0 := by
    have : aeval a (g.map (algebraMap A S)) = aeval a (minpoly (ResidueField A) a) := by
      rw [← hgmap, aeval_def, aeval_def, eval₂_map, eval₂_map]
      rfl
    rw [this, minpoly.aeval]
  have h2 : aeval a (derivative (g.map (algebraMap A S))) ≠ 0 := by
    have : aeval a (derivative (g.map (algebraMap A S))) =
        aeval a (derivative (minpoly (ResidueField A) a)) := by
      rw [← hgmap, derivative_map, derivative_map, aeval_def, aeval_def, eval₂_map, eval₂_map]
      rfl
    rw [this]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)
  have hensel := (HenselianLocalRing.TFAE S).out 1 2
  obtain ⟨α, hα, hαa⟩ := hensel.mp ‹_› _ (hg.map (algebraMap A S)) a h1 h2
  -- the uniformizers
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (x := algebraMap A S π) (by simpa using (map_ne_zero_iff _ hinj).mpr hπ.ne_zero) hϖ
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · refine absurd (isUnit_of_map_unit (algebraMap A S) π ?_) hπ.not_isUnit
      rw [hu, pow_zero, mul_one]
      exact u.isUnit
    · exact he
  have hϖe : ϖ ^ e = algebraMap A S π * (u⁻¹ : Sˣ) := by
    rw [hu, mul_right_comm, Units.mul_inv, one_mul]
  refine ⟨α, ϖ, g, e, π, u⁻¹, hg, hgmap ▸ hsep, ?_, he, hπ, hϖe, ?_⟩
  · rwa [IsRoot, eval_map_algebraMap] at hα
  -- `S = A[α] + ϖ S`
  have hstep (x : S) : ∃ b ∈ Algebra.adjoin A {α}, ∃ y, x = b + ϖ * y := by
    have hx : residue S x ∈ Algebra.adjoin (ResidueField A) {a} := by
      have h3 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic
      rw [← h3, ha]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, rfl⟩ := map_surjective _ residue_surjective p
    have hq : residue S (aeval α q) = residue S x := by
      rw [← hp, aeval_def, hom_eval₂, hcomp, hαa]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_map]
    have hm : x - aeval α q ∈ maximalIdeal S := by
      rw [← residue_eq_zero_iff, map_sub, hq, sub_self]
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
    obtain ⟨y, hy⟩ := hm
    exact ⟨aeval α q, aeval_mem_adjoin_singleton _ _, y, by rw [← hy]; ring⟩
  -- Nakayama's lemma over `A`
  have hN : (⊤ : Submodule A S) ≤ (Submodule.span (Algebra.adjoin A {α})
      ((fun j ↦ ϖ ^ j) '' Set.Iio e)).restrictScalars A := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal A) Module.Finite.fg_top
      (maximalIdeal_le_jacobson _) fun x _ ↦ ?_
    obtain ⟨m, hm, y, rfl⟩ := exists_mem_span_pow_add hstep e x
    refine Submodule.add_mem_sup hm ?_
    rw [hϖe, mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem_smul hπ.not_isUnit trivial
  exact eq_top_iff.mpr fun x _ ↦ hN (x := x) trivial

end SectionConjecture.Standard.UnramifiedEisenstein
