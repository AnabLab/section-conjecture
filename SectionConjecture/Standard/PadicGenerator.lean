import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.Normed.Field.Krasner
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Rational defining polynomials for finite extensions of the p-adic numbers

If two finite extensions of `ℚ_[p]` agree on which rational polynomials have roots,
we can test a defining polynomial of one extension in the other by choosing a
generator with rational minimal polynomial. This is the field comparison in
Koenigsmann, arXiv:math/0305226v1, Facts 2.1–2.2 (pp. 8–9), for Proposition 2.4(2)
as used in §7 of *The p-adic section conjecture* (6 October 2026).

We approximate a primitive defining polynomial as in the manuscript, “Algebraic
constants and the selected place” (`trperiod.tex`, lines 768–774). Krasner's lemma
gives an inclusion of simple extensions. The degree bound makes it an equality
and ensures that the approximating polynomial is still irreducible over `ℚ_[p]`.
-/

namespace SectionConjecture.Standard

open Filter IntermediateField Polynomial
open scoped Topology

/-- The degree comparison for Koenigsmann, Fact 2.2. If `F(b)` contains `F(a)` and
`b` satisfies a monic equation of degree `[F(a) : F]`, the fields coincide and the
equation is minimal. -/
private theorem adjoin_eq_and_minpoly_eq {F L : Type*} [Field F] [Field L] [Algebra F L]
    {a b : L} (ha : IsIntegral F a) (hab : a ∈ F⟮b⟯) {g : F[X]} (hg : g.Monic)
    (hb : aeval b g = 0) (hdeg : g.natDegree = (minpoly F a).natDegree) :
    F⟮a⟯ = F⟮b⟯ ∧ minpoly F b = g := by
  have hbi : IsIntegral F b := ⟨g, hg, hb⟩
  have hdvd := minpoly.dvd F b hb
  have := adjoin.finiteDimensional hbi
  have heq : F⟮a⟯ = F⟮b⟯ := by
    apply eq_of_le_of_finrank_le (adjoin_simple_le_iff.mpr hab)
    rw [adjoin.finrank hbi, adjoin.finrank ha, ← hdeg]
    exact natDegree_le_of_dvd hdvd hg.ne_zero
  refine ⟨heq, eq_of_dvd_of_natDegree_le_of_leadingCoeff hdvd ?_ ?_⟩
  · rw [hdeg, ← adjoin.finrank ha, heq, adjoin.finrank hbi]
  · rw [(minpoly.monic hbi).leadingCoeff, hg.leadingCoeff]

/-- The Krasner approximation in `trperiod.tex`, lines 768–774, within an algebraic
closure. The new generator has a rational defining polynomial of the same degree. -/
private theorem exists_rat_minpoly_adjoin (p : ℕ) [Fact p.Prime] {L : Type*}
    [NormedField L] [NormedAlgebra ℚ_[p] L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ_[p] L]
    (a : L) : ∃ (b : L) (g : ℚ[X]),
      ℚ_[p]⟮a⟯ = ℚ_[p]⟮b⟯ ∧ minpoly ℚ_[p] b = g.map (algebraMap ℚ ℚ_[p]) := by
  let f := minpoly ℚ_[p] a
  have ha : IsIntegral ℚ_[p] a := Algebra.IsIntegral.isIntegral a
  let d : ℝ := f.natDegree
  have hd : 0 < d := Nat.cast_pos.mpr (minpoly.natDegree_pos ha)
  -- The root error bound tends to zero, so one tolerance works for all other conjugates.
  let bound (ε : ℝ) := ((d + 1) * ε) ^ d⁻¹ * max ‖a‖ 1
  have hlim : Tendsto bound (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ ↦ (d + 1) * ε) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (d + 1)
    simpa only [zero_mul] using (h.rpow_const_nhds_zero (inv_pos.mpr hd)).mul_const (max ‖a‖ 1)
  have hsep : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ c ∈ f.rootSet L \ {a}, bound ε < ‖a - c‖ := by
    refine (f.rootSet_finite L).sdiff.eventually_all.mpr fun c hc ↦ ?_
    exact hlim.eventually (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hc.2))))
  obtain ⟨ε, hε, hsmall⟩ := hsep.exists_gt
  obtain ⟨g, hg, hdeg, hcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt
      (K := ℚ) (Padic.denseRange_ratCast p) (minpoly.monic ha) hε
  have hdeg' : (g.map (algebraMap ℚ ℚ_[p])).natDegree = f.natDegree :=
    (hg.natDegree_map _).trans hdeg.symm
  obtain ⟨b, hb, hdist⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε
    (minpoly.aeval ℚ_[p] a) (minpoly.monic ha) (hg.map _) hdeg' hcoeff (IsAlgClosed.splits _)
  refine ⟨b, g, adjoin_eq_and_minpoly_eq ha ?_ (hg.map _) (mem_aroots.mp hb).2 hdeg'⟩
  refine IsKrasner.krasner (minpoly.irreducible ha).separable (IsAlgClosed.splits _)
    (Algebra.IsIntegral.isIntegral b) fun c hc hne ↦ ?_
  exact hdist.trans (hsmall c ⟨(isConjRoot_iff_mem_minpoly_rootSet ha).mp hc, hne.symm⟩)

/-- Every finite extension of `ℚ_[p]` has a primitive element whose minimal polynomial
over `ℚ_[p]` has rational coefficients. This is the generator needed to compare fields
by rational polynomial roots in Koenigsmann, Facts 2.1–2.2. -/
theorem exists_rat_minpoly (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] :
    ∃ (x : K) (g : Polynomial ℚ),
      ℚ_[p]⟮x⟯ = ⊤ ∧ minpoly ℚ_[p] x = g.map (algebraMap ℚ ℚ_[p]) := by
  let L := AlgebraicClosure ℚ_[p]
  let : NormedField L := spectralNorm.normedField ℚ_[p] L
  let : NormedAlgebra ℚ_[p] L := spectralNorm.normedAlgebra ℚ_[p] L
  let e := IsAlgClosed.lift (R := ℚ_[p]) (S := K) (M := L)
  obtain ⟨x, hx⟩ := Field.exists_primitive_element ℚ_[p] K
  obtain ⟨b, g, heq, hg⟩ := exists_rat_minpoly_adjoin p (e x)
  have hrange : ℚ_[p]⟮b⟯ = e.fieldRange := by
    rw [← heq, ← Set.image_singleton, ← adjoin_map, hx, ← AlgHom.fieldRange_eq_map]
  have hb : b ∈ e.fieldRange := hrange ▸ mem_adjoin_simple_self ℚ_[p] b
  obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hb
  refine ⟨y, g, IntermediateField.map_injective e ?_, ?_⟩
  · rw [adjoin_map, Set.image_singleton, hrange, AlgHom.fieldRange_eq_map]
  · rwa [← minpoly.algHom_eq e e.injective]

end SectionConjecture.Standard
