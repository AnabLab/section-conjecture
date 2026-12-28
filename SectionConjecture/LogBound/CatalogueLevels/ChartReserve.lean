import SectionConjecture.LogBound.CatalogueLevels.PaidChartsField

/-!
# Reserve the coefficient field of the issued chart table

Trchoice 394–421. The number field of the issued banks covers the
actual route tests, chart series, marked roots and scalar offsets
before any observation of the layer.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Transport Adapter
open SeedEstimates
open scoped Grid

/-- Every enlargement still works for every wire of the reserved
tables. The field is fixed before the sample or any scalar payment. -/
theorem ChartField.reserve {L : Type} [Finite L] {I : L → Type} [∀ l, Finite (I l)]
    (t : ∀ l, I l → ChartField) (p : L → Pool) (o : L → Extras) :
    ∃ F : IntermediateField ℚ qbar, NumberField F ∧
      ∀ E : IntermediateField ℚ qbar, F ≤ E →
        Nonempty (∀ l, BranchData (p l) (o l) E.val.toRingHom) ∧
        ∀ (k : ℝ) (l : L), ChartField.Covers k (t l) (o l) E := by
  classical
  let _ := Fintype.ofFinite L
  let _ (l : L) := Fintype.ofFinite (I l)
  let routes (l : L) := Finset.univ.biUnion (fun i => (t l i).route)
  let fields (l : L) := ⨆ i, (t l i).E
  have fg : (⨆ l, fields l).FG := by
    apply IntermediateField.fg_iSup
    intro l
    apply IntermediateField.fg_iSup
    intro i
    have := (t l i).finite
    exact IntermediateField.essFiniteType_iff.mp inferInstance
  obtain ⟨s, hs⟩ := fg
  -- branchField itself includes the offsets, even for an empty chart table.
  obtain ⟨F, nf, work⟩ := branchField p o ((Finset.univ.biUnion routes) ∪ s)
  refine ⟨F, nf, ?_⟩
  intro E hE
  obtain ⟨ht, ⟨b⟩⟩ := work E.val.toRingHom fun x hx => ⟨⟨x, hE hx⟩, rfl⟩
  have sub : (⨆ l, fields l) ≤ E := by
    rw [← hs]
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    obtain ⟨y, hy⟩ := ht (Finset.mem_union_right _ hx)
    rw [← hy]
    exact y.property
  refine ⟨⟨b⟩, ?_⟩
  intro k l B _ ι _ J α m h
  refine ⟨?_, (b l).cover, ?_⟩
  · intro x hx
    change x ∈ m.routeTest at hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i, hr, _⟩ := h j
    have hx' : x ∈ routes l := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hr hj⟩
    exact ht (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hx'⟩))
  · intro j a ha e
    obtain ⟨i, _, hc⟩ := h j
    have incl : (t l i).E ≤ E :=
      (le_iSup (fun i => (t l i).E) i).trans ((le_iSup fields l).trans sub)
    exact ⟨⟨_, incl (hc a ha e)⟩, rfl⟩

end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
