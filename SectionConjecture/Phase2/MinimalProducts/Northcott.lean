import Heights.Absolute.Northcott
import SectionConjecture.Phase2.MinimalProducts.Heights

/-!
# Northcott's theorem for algebraic numbers and for forms

Northcott's theorem in bounded degree (`Heights.Absolute.finite_setOf_finrank_le_logHeight_le`, for
`AlgebraicClosure ℚ`) is transferred to an arbitrary algebraic extension `k` of `ℚ` and to the
absolute height `OAI.NumberTheory.Transcendence.Arith.height`. Forms of bounded degree with
coefficients in number fields of bounded degree and with bounded projective coefficient height are
then, up to scaling, finite in number. This is used in §5 of *The Abelian Zilber–Pink Conjecture*
(24 September 2026, `05-minimal.tex`, lines 219–222).
-/

open MvPolynomial OAI.NumberTheory.Transcendence Arith Module IntermediateField

namespace SectionConjecture.Phase2.MinimalProducts

/-- The absolute height of an element of a number field is the absolute height of its image in
`AlgebraicClosure ℚ`. -/
theorem logHeight_one_eq_height {L : Type} [Field L] [NumberField L]
    (φ : L →+* AlgebraicClosure ℚ) (b : L) :
    Heights.Absolute.logHeight ![1, φ b] = height b := by
  rw [Heights.Absolute.logHeight_one_comp_ringHom, height_eq]

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- An algebraic number has a conjugate in `AlgebraicClosure ℚ`, of the same degree and height. -/
theorem exists_conjugate (c : k) : ∃ a : AlgebraicClosure ℚ, minpoly ℚ a = minpoly ℚ c ∧
    Heights.Absolute.logHeight ![1, a] = height c := by
  have hc : IsIntegral ℚ c := (Algebra.IsAlgebraic.isAlgebraic c).isIntegral
  have : FiniteDimensional ℚ ℚ⟮c⟯ := adjoin.finiteDimensional hc
  have : NumberField ℚ⟮c⟯ := { }
  let φ : ℚ⟮c⟯ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  refine ⟨φ (AdjoinSimple.gen ℚ c), ?_, ?_⟩
  · rw [minpoly.algHom_eq φ φ.injective, minpoly_gen]
  · refine (logHeight_one_eq_height φ.toRingHom _).trans ?_
    rw [← height_map ℚ⟮c⟯.val, coe_val, AdjoinSimple.coe_gen]

/-- **Northcott's theorem**: an algebraic extension of `ℚ` has only finitely many elements of
bounded degree and bounded absolute height. -/
theorem finite_setOf_finrank_le_height_le (d : ℕ) (C : ℝ) :
    {c : k | finrank ℚ ℚ⟮c⟯ ≤ d ∧ height c ≤ C}.Finite := by
  classical
  refine ((Heights.Absolute.finite_setOf_finrank_le_logHeight_le d C).biUnion fun a _ =>
    ((minpoly ℚ a).aroots k).toFinset.finite_toSet).subset ?_
  rintro c ⟨hd, hC⟩
  have hc : IsIntegral ℚ c := (Algebra.IsAlgebraic.isAlgebraic c).isIntegral
  obtain ⟨a, ha, hac⟩ := exists_conjugate c
  refine Set.mem_biUnion (x := a) ⟨?_, hac.trans_le hC⟩ ?_
  · rwa [adjoin.finrank (Heights.Absolute.isIntegral a), ha, ← adjoin.finrank hc]
  · rw [Finset.mem_coe, Multiset.mem_toFinset, ha, Polynomial.mem_aroots]
    exact ⟨minpoly.ne_zero hc, minpoly.aeval ℚ c⟩

variable (k) (σ : Type) [Fintype σ]

/-- **Northcott's theorem for forms**: there is a finite set of polynomials which contains a
nonzero multiple of every form of degree at most `D` whose coefficients lie in a number field of
degree at most `B` and have projective height at most `C`. -/
theorem exists_finite_smul_mem (D B : ℕ) (C : ℝ) :
    ∃ G : Set (MvPolynomial σ k), G.Finite ∧
      ∀ (K : IntermediateField ℚ k) [FiniteDimensional ℚ K], finrank ℚ K ≤ B →
        ∀ (f : MvPolynomial σ k), (∀ α, coeff α f ∈ K) → ∀ e ≤ D, f.IsHomogeneous e →
          projectiveHeight (fun α => coeff α f) ≤ C → ∃ c : k, c ≠ 0 ∧ c • f ∈ G := by
  classical
  set T : Set k := insert 0 {c : k | finrank ℚ ℚ⟮c⟯ ≤ B ∧ height c ≤ C}
  have hT : T.Finite := (finite_setOf_finrank_le_height_le B C).insert 0
  let E : Finset (σ →₀ ℕ) := (Finset.range (D + 1)).biUnion fun e => expo e
  refine ⟨{g | g.support ⊆ E ∧ ∀ α, coeff α g ∈ T}, ?_, ?_⟩
  · refine Set.Finite.of_injOn (f := fun g (α : E) => coeff α.1 g)
      (t := {u | ∀ α, u α ∈ T}) (fun g hg α => hg.2 α) ?_ (Set.Finite.pi' fun _ => hT)
    intro g hg g' hg' h
    ext α
    by_cases hα : α ∈ E
    · exact congrFun h ⟨α, hα⟩
    · rw [notMem_support_iff.mp fun h => hα (hg.1 h), notMem_support_iff.mp fun h => hα (hg'.1 h)]
  · intro K _ hB f hK e he hf hC
    rcases eq_or_ne f 0 with rfl | h0
    · exact ⟨1, one_ne_zero, by simp [T]⟩
    obtain ⟨β, hβ⟩ := ne_zero_iff.mp h0
    refine ⟨(coeff β f)⁻¹, inv_ne_zero hβ, fun α hα => ?_, fun α => Or.inr ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_range.mpr (Nat.lt_succ_of_le he),
        support_subset_expo hf (support_smul hα)⟩
    · have hq : coeff α ((coeff β f)⁻¹ • f) = coeff α f / coeff β f := by
        exact (coeff_smul α _ f).trans (div_eq_inv_mul _ _).symm
      have hr : (Set.range fun α => coeff α f).Finite := finiteRange_mvCoeff f
      rw [hq]
      refine ⟨(finrank_le_of_le_right ?_).trans hB, ?_⟩
      · exact adjoin_simple_le_iff.mpr (K.div_mem (hK α) (hK β))
      · rw [← affineHeight_ratios hr hβ] at hC
        exact (height_le_affineHeight (x := fun α => coeff α f / coeff β f)
          (hr.image (· / coeff β f) |>.subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩))
          α).trans hC

end SectionConjecture.Phase2.MinimalProducts
