import SectionConjecture.Standard.IsolatedSolution
import SectionConjecture.Standard.IsolatedSolution.DescendPolynomials
import SectionConjecture.Standard.IsolatedSolution.FiniteBase
import SectionConjecture.Standard.IsolatedSolution.ResidueTest

/-!
# Lifting isolated solutions over the algebraic closure of the p-adics

For §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*. The
coefficient ring of the polynomial norm construction is generally not
Noetherian. Descend the equations, a principal open and the chosen point
to a single finite extension, keeping the geometric test for isolation
over the original residue field.
-/

namespace SectionConjecture.Standard.IsolatedSolution

open IsLocalRing MvPolynomial FundamentalInequality

variable {ι : Type} {κ : Type*} {L : Type} [Field L] {U : ValuationSubring L}

/-- A lift sufficiently close to the prescribed point is integral, and
its equations and residue classes can be read in the valuation ring. -/
private theorem to_valuation_ring (c : ι → U) (F : κ → MvPolynomial ι U)
    (y : ι → L) (hy : ∀ i, eval₂ U.subtype y (F i) = 0)
    (hm : ∀ i, U.valuation (y i - c i) < 1) :
    ∃ z : ι → U, (∀ i, eval z (F i) = 0) ∧ ∀ i, residue U (z i) = residue U (c i) := by
  have h (i : ι) : y i - c i ∈ U.nonunits := U.mem_nonunits_iff.mpr (hm i)
  have hyU (i : ι) : y i ∈ U := by
    have hh : y i - c i ∈ U := U.nonunits_le (h i)
    simpa using add_mem hh (c i).property
  let z : ι → U := fun i ↦ ⟨y i, hyU i⟩
  refine ⟨z, fun i ↦ ?_, fun i ↦ ?_⟩
  · apply (show Function.Injective U.subtype from Subtype.val_injective)
    rw [eval₂_comp, map_zero]
    exact hy i
  · rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact U.coe_mem_nonunits_iff.mp (h i)

/-- Transfer a polynomial nonvanishing test down to a finite extension and
apply it to the geometric solutions there. -/
private theorem descend_test {K : Type} [Field K] [Algebra K L] {O : ValuationSubring K}
    (hU : U.comap (algebraMap K L) = O)
    (halg : letI := FundamentalInequality.residueAlgebra hU
            Algebra.IsAlgebraic (ResidueField O) (ResidueField U))
    (c : ι → O) (F : κ → MvPolynomial ι O) (g : MvPolynomial ι O)
    (hg : eval c g ∉ maximalIdeal O)
    (h : ∀ (E : Type) [Field E] [IsAlgClosed E] [Algebra (ResidueField U) E] (y : ι → E),
      let φ := (algebraMap (ResidueField U) E).comp (residue U)
      (∀ j, eval₂ φ y (map (toMap hU) (F j)) = 0) →
      eval₂ φ y (map (toMap hU) g) ≠ 0 → ∀ i, IsIntegral (ResidueField U) (y i)) :
    ∀ (E : Type) [Field E] [IsAlgClosed E] [Algebra O E],
      RingHom.ker (algebraMap O E) = maximalIdeal O → ∀ y : ι → E,
      (∀ i, aeval y (F i) = 0) →
      (∀ a : MvPolynomial ι O, eval c a ∉ maximalIdeal O → aeval y a ≠ 0) →
      ∀ i, IsIntegral O (y i) := by
  let := FundamentalInequality.residueAlgebra hU
  have : Algebra.IsAlgebraic (ResidueField O) (ResidueField U) := halg
  refine integral_of_residue_test (ResidueField U) c F g hg ?_
  intro E _ _ _ y
  have he : ((algebraMap (ResidueField U) E).comp (residue U)).comp (toMap hU) =
      (algebraMap (ResidueField U) E).comp
        ((algebraMap (ResidueField O) (ResidueField U)).comp (residue O)) := by
    ext x
    simp only [RingHom.comp_apply, FundamentalInequality.residueAlgebra_algebraMap_residue hU]
  have h' := h E y
  simp only [eval₂_map, he] at h'
  exact h'

variable {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] L] [Algebra.IsAlgebraic ℚ_[p] L]
  [IsAlgClosed L] [Fintype ι] [Fintype κ]

/-- Over an algebraic closure of the p-adics, a solution in the residue
field of as many equations as variables lifts with exactly the specified
residues if all geometric solutions on a principal open containing it
have coordinates algebraic over the residue field. -/
theorem lift_padic (U : ValuationSubring L)
    (hU : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap ℚ_[p] L a ∈ U)
    (hp : (p : L)⁻¹ ∉ U) (c : ι → U) (F : κ → MvPolynomial ι U)
    (hcard : Fintype.card κ ≤ Fintype.card ι) (hF : ∀ i, eval c (F i) ∈ maximalIdeal U)
    (g : MvPolynomial ι U) (hg : eval c g ∉ maximalIdeal U)
    (hisol : ∀ (E : Type) [Field E] [IsAlgClosed E] [Algebra (ResidueField U) E] (y : ι → E),
      let φ := (algebraMap (ResidueField U) E).comp (residue U)
      (∀ j, eval₂ φ y (F j) = 0) → eval₂ φ y g ≠ 0 → ∀ i, IsIntegral (ResidueField U) (y i)) :
    ∃ z : ι → U, (∀ i, eval z (F i) = 0) ∧ ∀ i, residue U (z i) = residue U (c i) := by
  let G : Option κ → MvPolynomial ι U := fun j ↦ j.elim g F
  obtain ⟨s, hs, h⟩ := exists_descended_valuation_polynomials ℚ_[p] U c G
  obtain ⟨K, hK, _, halg, hH, _, hN, hdim, hne, hres⟩ :=
    exists_finite_padic_base U hU hp s hs
  let O := U.comap (algebraMap K L)
  have hO : U.comap (algebraMap K L) = O := rfl
  let : Algebra O L := ((algebraMap K L).comp (algebraMap O K)).toAlgebra
  have : IsScalarTower O K L := .of_algebraMap_eq' rfl
  obtain ⟨c₀, G₀, hc, hG⟩ := h K hK
  let F₀ := fun j ↦ G₀ (some j)
  have hc' : toMap hO ∘ c₀ = c := funext hc
  have hF' (j : κ) : map (toMap hO) (F₀ j) = F j := hG (some j)
  have hg' : map (toMap hO) (G₀ none) = g := hG none
  have he (a : MvPolynomial ι O) : eval c₀ a ∈ maximalIdeal O ↔
      eval c (map (toMap hO) a) ∈ maximalIdeal U := by
    rw [eval_map, ← hc', ← eval₂_comp, ← O.coe_mem_nonunits_iff, ← U.coe_mem_nonunits_iff]
    exact mem_nonunits_comap
  have hf (j : κ) : eval c₀ (F₀ j) ∈ maximalIdeal O := by
    rw [he, hF']
    exact hF j
  have hn : eval c₀ (G₀ none) ∉ maximalIdeal O := by rwa [he, hg']
  obtain ⟨y, hy, hm⟩ := lift_of_integral O hne c₀ F₀ hcard hf
    (descend_test hO hres c₀ F₀ (G₀ none) hn (by simp_rw [hF', hg']; exact hisol)) U hO
  refine to_valuation_ring c F y (fun j ↦ ?_) (fun i ↦ ?_)
  · rw [← hF', eval₂_map]
    exact hy j
  · rw [← hc']
    exact hm i

end SectionConjecture.Standard.IsolatedSolution
