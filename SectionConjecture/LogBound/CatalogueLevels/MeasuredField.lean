import SectionConjecture.LogBound.CatalogueLevels.ScalarDay

/-!
# One scalar field for the measured wires

Trchoice 6–28, 89–104 and 397–421. The table contains the pools
and extras of every occurrence at this index. Include the finite
route tests and fields of coefficients of the moved series before
making any archimedean observation.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Transport Adapter GridEstimates
open Transport.Port (arch)
open Construction SeedEstimates
open scoped Grid

variable {Z L : Type} [Finite L] {w : Regime} {D : ℝ} {bill : Z → WireCost}
    {k η : ℝ} {Y : ThermalData k} {δ : Z → ℝ}

/-- The field is chosen for all occurrences, including the coefficient
fields of the moved series. In any enlargement choose the branches
once. Only the last bound needs to hold at the measured embedding. -/
theorem ScalarDay.measured (paid : ScalarDay w D bill Y η δ)
    (hk : 1 ≤ k) (p : L → Pool) (o : L → Extras)
    (t : L → Finset qbar) (E : L → IntermediateField ℚ qbar)
    (hE : ∀ l, FiniteDimensional ℚ (E l)) :
    ∃ F : IntermediateField ℚ qbar, NumberField F ∧
      ∀ {K : Type} [Field K] (φ : K →+* qbar), (F : Set qbar) ⊆ Set.range φ →
        (∀ l, (t l : Set qbar) ⊆ Set.range φ) ∧
        (∀ l, (E l : Set qbar) ⊆ Set.range φ) ∧
        ∃ b : ∀ l, BranchData (p l) (o l) φ,
          ∀ l z n β (σ : qbar →+* ℂ),
            branchBound w.C (p l).tax n ≤ (bill z).M → β ≤ w.βmax → η ≤ β →
            (p l).w.s (arch σ) ≤ D →
            (p l).TestedData (o l) n k η σ φ
              ((b l).branch (pitch k w.C β)) (bill z).M := by
  classical
  let _ := Fintype.ofFinite L
  have fg : (⨆ l, E l).FG := by
    apply IntermediateField.fg_iSup
    intro l
    have := hE l
    exact IntermediateField.essFiniteType_iff.mp inferInstance
  obtain ⟨s, hs⟩ := fg
  obtain ⟨F, nf, work⟩ := paid.2 p o ((Finset.univ.biUnion t) ∪ s)
  refine ⟨F, nf, ?_⟩
  intro K _ φ cover
  have : CharZero K := φ.charZero
  obtain ⟨ht, b, tests⟩ := work φ cover
  have sub : (⨆ l, E l) ≤ φ.toRatAlgHom.fieldRange := by
    rw [← hs]
    exact IntermediateField.adjoin_le_iff.mpr fun x hx => ht (Finset.mem_union_right _ hx)
  refine ⟨fun l _ hx => ht (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hx⟩)),
    fun l _ hx => sub (le_iSup E l hx), b, ?_⟩
  intro l z n β σ fee hi lo localBound
  apply tests l z n σ β fee hi
  exact localBound.trans (le_mul_of_one_le_right
    (((p l).w.s.nonneg _).trans localBound) (Real.one_le_rpow hk (sub_nonneg.mpr lo)))

end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
