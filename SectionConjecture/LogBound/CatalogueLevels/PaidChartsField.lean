import SectionConjecture.LogBound.CatalogueLevels.FieldApplications

/-!
# One field for all the charts of a scalar occurrence

Trchoice 6–28, 397–421. Reserve a finite family of charts for each
scalar occurrence before drawing a program. Every wire can use any
one of its charts. The family need not have the shape or the size
of the program at the measured embedding.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Transport Adapter GridEstimates
open Transport.Port (arch)
open Construction SeedEstimates SeedEstimates.ArchSlice
open scoped Grid

/-- One chart before choosing its input series or a marking. -/
structure ChartField where
  route : Finset qbar
  E : IntermediateField ℚ qbar
  finite : FiniteDimensional ℚ E

/-- The three requirements of `EntryPrograms.Over` for any moving
program whose wires use the listed charts and scalar extras. -/
def ChartField.Covers {I : Type} (k : ℝ) (t : I → ChartField) (o : Extras)
    (F : IntermediateField ℚ qbar) : Prop :=
  ∀ {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
      {J α : ℝ} (m : Moving ι k J α),
    (∀ j, ∃ i, (m.r j).routeTest ⊆ (t i).route ∧
      ∀ a ∈ (m.r j).s.moved, ∀ e, ((m.r j).s.U a).coeff e ∈ (t i).E) →
    (↑m.routeTest ⊆ Set.range F.val.toRingHom) ∧
    (↑o.2.1 ⊆ Set.range F.val.toRingHom) ∧
    ∀ j, (m.r j).InputsOver F.val.toRingHom

variable {Z L : Type} [Finite L] {w : Regime} {D : ℝ} {bill : Z → WireCost}
    {k η : ℝ} {Y : ThermalData k} {δ : Z → ℝ}
    {I : L → Type} [∀ l, Finite (I l)] (t : ∀ l, I l → ChartField)

/-- Use an index of the finite table for each wire. The same chart
may recur, with different transports, input tuples or vertex frames. -/
theorem ScalarDay.on_charts (paid : ScalarDay w D bill Y η δ)
    (hk : 1 ≤ k) (p : L → Pool) (o : L → Extras) :
    ∃ F : IntermediateField ℚ qbar, NumberField F ∧
      ∃ b : ∀ l, BranchData (p l) (o l) F.val.toRingHom, ∀ l,
        ChartField.Covers k (t l) (o l) F ∧
        ∀ z n β (σ : qbar →+* ℂ),
          branchBound w.C (p l).tax n ≤ (bill z).M → β ≤ w.βmax → η ≤ β →
          (p l).w.s (arch σ) ≤ D →
          (p l).TestedData (o l) n k η σ F.val.toRingHom
            ((b l).branch (pitch k w.C β)) (bill z).M := by
  classical
  let _ (l : L) := Fintype.ofFinite (I l)
  let routes (l : L) := Finset.univ.biUnion (fun i => (t l i).route)
  let fields (l : L) := ⨆ i, (t l i).E
  have hE (l : L) : FiniteDimensional ℚ (fields l) := by
    let _ : ∀ i, FiniteDimensional ℚ (t l i).E := fun i => (t l i).finite
    exact IntermediateField.finiteDimensional_iSup_of_finite
  obtain ⟨F, nf, b, use⟩ := paid.entry_field hk p o routes fields hE
  refine ⟨F, nf, b, fun l => ⟨?_, (use l).2⟩⟩
  intro B _ ι _ J α m h
  apply (use l).1 m
  · intro a ha
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨i, hr, _⟩ := h j
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hr hj⟩
  · intro j a ha e
    obtain ⟨i, _, hc⟩ := h j
    exact ⟨⟨_, le_iSup (fun i => (t l i).E) i (hc a ha e)⟩, rfl⟩

end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
