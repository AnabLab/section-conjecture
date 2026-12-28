import SectionConjecture.LogBound.CatalogueLevels.MeasuredField
import SectionConjecture.LogBound.PriceChange.MovingBudget

/-!
# A common coefficient place for the scalar tests and moving routes

Trchoice 6–28, 89–104. Check the route and the moved series on
their original fields and the scalar program on its actual extras.
The same number field then works at every measured occurrence.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Transport Adapter GridEstimates
open Transport.Port (arch)
open Construction SeedEstimates SeedEstimates.ArchSlice
open scoped Grid

variable {Z L : Type} [Finite L] {w : Regime} {D : ℝ} {bill : Z → WireCost}
    {k η : ℝ} {Y : ThermalData k} {δ : Z → ℝ}

/-- The first output for each occurrence is the conjunction required
by `EntryPrograms.Over` with scalar extras `o l`. The second uses the
same field and the same branch at all embeddings and both depths. -/
theorem ScalarDay.entry_field (paid : ScalarDay w D bill Y η δ)
    (hk : 1 ≤ k) (p : L → Pool) (o : L → Extras)
    (t : L → Finset qbar) (E : L → IntermediateField ℚ qbar)
    (hE : ∀ l, FiniteDimensional ℚ (E l)) :
    ∃ F : IntermediateField ℚ qbar, NumberField F ∧
      ∃ b : ∀ l, BranchData (p l) (o l) F.val.toRingHom, ∀ l,
        (∀ {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
            {J α : ℝ} (m : Moving ι k J α),
          m.routeTest ⊆ t l → (∀ j, (m.r j).InputsOver (E l).val.toRingHom) →
          (↑m.routeTest ⊆ Set.range F.val.toRingHom) ∧
          (↑(o l).2.1 ⊆ Set.range F.val.toRingHom) ∧
          ∀ j, (m.r j).InputsOver F.val.toRingHom) ∧
        ∀ z n β (σ : qbar →+* ℂ),
          branchBound w.C (p l).tax n ≤ (bill z).M → β ≤ w.βmax → η ≤ β →
          (p l).w.s (arch σ) ≤ D →
          (p l).TestedData (o l) n k η σ F.val.toRingHom
            ((b l).branch (pitch k w.C β)) (bill z).M := by
  obtain ⟨F, nf, work⟩ := paid.measured hk p o t E hE
  obtain ⟨routes, coeff, b, tests⟩ :=
    work F.val.toRingHom fun x hx => ⟨⟨x, hx⟩, rfl⟩
  refine ⟨F, nf, b, fun l => ⟨?_, tests l⟩⟩
  intro B _ ι _ J α m ht hm
  refine ⟨fun _ hx => routes l (ht hx), (b l).cover, ?_⟩
  intro j i hi a
  obtain ⟨u, hu⟩ := hm j i hi a
  apply coeff l
  rw [← hu]
  exact u.property

end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
