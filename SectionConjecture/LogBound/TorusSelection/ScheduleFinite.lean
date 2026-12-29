import SectionConjecture.LogBound.TorusSelection.ScheduleReceiver
import SectionConjecture.LogBound.TorusSelection.ScheduleRadius
import SectionConjecture.LogBound.TorusSelection.FinalPrices

/-!
# A common schedule for the displayed routes and the scalar templates

Trchoice 348–425. The finite families are supplied before the prices.
The application identifies the template of each issue and supplies the
comparisons on its actual reset, last gate and transfer. No condition is
imposed on a program outside the supplied families.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SeedEstimates MarkedWindows

/-- The bounds read at the fixed display and at the individual tests.
The scalar weight includes the scalar edge test independently of the
rank used for the moving columns. -/
structure ScheduleTemplates where
  Scalar : Type
  scalarFinite : Finite Scalar
  scalar : Scalar → CuspRoute.Template
  Moving : Type
  movingFinite : Finite Moving
  length : Moving → ℕ
  jets : Moving → ℕ
  level : Moving → ℕ
  Test : ℕ → Type
  testFinite : ∀ j, Finite (Test j)
  letters : ∀ j, Test j → ℕ
  terminal : ∀ j, Test j → ℝ
  fees : ∀ j, Test j → ReceiverFees

attribute [local instance] ScheduleTemplates.scalarFinite ScheduleTemplates.movingFinite
  ScheduleTemplates.testFinite

/-- Obligation for each issue, at the original level j. Take `used` to be
`fun t => t.Used v b temp M weight` at the selected scalar route v,
before assigning labels. The moving test chooses one
index for its letters, terminal and the three gates. At a physical row
take `paid` to be `F.RealizesFees last transfer T first second ρ`. -/
structure ScheduleTemplates.Realizes (S : ScheduleTemplates) (j : ℕ)
    (used : CuspRoute.Template → Prop) (length jets order letters : ℕ)
    (terminal : ℝ) (paid : ReceiverFees → Prop) : Prop where
  stops : ∃ i, used (S.scalar i)
  moving : ∃ i, length ≤ S.length i ∧ jets ≤ S.jets i ∧ order ≤ S.level i
  test : ∃ i, letters ≤ S.letters j i ∧ terminal ≤ S.terminal j i ∧ paid (S.fees j i)

/-- The ten comparisons at the actual templates. The same positive
clearance works at every scalar embedding. The receiver comparison
uses the reset and both outgoing gates at the same test. -/
structure ScheduleOK (T : ScheduleTemplates) (loss : ℕ) (band : ℝ)
    (b : ScheduleBounds) : Prop where
  edges : (∀ i, (T.scalar i).tour.r.n ≤ b.edges) ∧ ∀ i, T.length i ≤ b.edges
  jets : (∀ i, (T.scalar i).tour.C ≤ b.jets) ∧ ∀ i, T.jets i ≤ b.jets
  order : loss ≤ b.order ∧ ∀ i, T.level i ≤ b.order
  origin : b.origin = 0
  format : ∀ j i, (T.letters j i : ℝ) + 2 ≤ b.format j
  terminal : ∀ j i, T.terminal j i ≤ b.terminal j
  receiver : ∀ j, 0 ≤ b.receiver j ∧ ∀ i, (T.fees j i).Covers (b.receiver j)
  band_eq : ∀ j, b.band j = band
  scalarWeight : ∀ i, (T.scalar i).weight ≤ b.scalarWeight
  scalarRadius : 1 ≤ b.scalarRadius ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ i, (T.scalar i).Covered δ b.scalarRadius

/-- Apply the same receiver fee on the same row that selected the
format bound. Both predicates in the hypothesis are evaluated before
choosing the index returned in this conclusion. -/
theorem ScheduleOK.receiver_at {S : ScheduleTemplates} {loss : ℕ} {band : ℝ}
    {b : ScheduleBounds} (ok : ScheduleOK S loss band b) {j : ℕ}
    {used : CuspRoute.Template → Prop} {length jets order letters : ℕ}
    {terminal : ℝ} {paid : ReceiverFees → Prop}
    (h : S.Realizes j used length jets order letters terminal paid) :
    (letters : ℝ) + 2 ≤ b.format j ∧ terminal ≤ b.terminal j ∧
      ∃ i, paid (S.fees j i) ∧ (S.fees j i).Covers (b.receiver j) := by
  obtain ⟨i, hl, ht, hp⟩ := h.test
  exact ⟨(add_le_add_left (Nat.cast_le.mpr hl) _).trans (ok.format j i),
    ht.trans (ok.terminal j i), i, hp, (ok.receiver j).2 i⟩

private theorem majorant {I X : Type} [Finite I] [LinearOrder X] [Nonempty X] (f : I → X) :
    ∃ x, ∀ i, f i ≤ x := by
  obtain ⟨x, hx⟩ := (Set.finite_range f).bddAbove
  exact ⟨x, fun i => hx (Set.mem_range_self i)⟩

/-- Take the finite maxima with the receiver and scalar estimates held
fixed. Nothing requires an inhabited test family or a chosen phase. -/
theorem schedule_finite (T : ScheduleTemplates) (loss : ℕ) (band : ℝ)
    (K : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j ∧ ∀ i, (T.fees j i).Covers (K j))
    (R : ℝ) (hR : 1 ≤ R) (hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ i, (T.scalar i).Covered δ R) :
    ∃ b : ScheduleBounds, ScheduleOK T loss band b := by
  obtain ⟨ls, hls⟩ := majorant fun i => (T.scalar i).tour.r.n
  obtain ⟨lm, hlm⟩ := majorant T.length
  obtain ⟨js, hjs⟩ := majorant fun i => (T.scalar i).tour.C
  obtain ⟨jm, hjm⟩ := majorant T.jets
  obtain ⟨w, hw⟩ := majorant fun i => (T.scalar i).weight
  obtain ⟨o, ho⟩ := majorant T.level
  choose f hf using fun j => majorant fun i => (T.letters j i : ℝ) + 2
  choose t ht using fun j => majorant (T.terminal j)
  refine ⟨⟨max ls lm, max js jm, max loss o, 0, f, t, K, fun _ => band, w, R⟩, ?_⟩
  exact ⟨⟨fun i => (hls i).trans (le_max_left _ _), fun i => (hlm i).trans (le_max_right _ _)⟩,
    ⟨fun i => (hjs i).trans (le_max_left _ _), fun i => (hjm i).trans (le_max_right _ _)⟩,
    ⟨le_max_left _ _, fun i => (ho i).trans (le_max_right _ _)⟩, rfl, hf, ht, hK,
    fun _ => rfl, hw, hR, hδ⟩

/-- Reserve all ten numbers before the price certificate at this stage. -/
theorem stage_schedule (T : ScheduleTemplates) (loss : ℕ) (band : ℝ) :
    ∃ b : ScheduleBounds, ScheduleOK T loss band b := by
  obtain ⟨K, hK⟩ := schedule_receiver T.fees
  obtain ⟨R, hR, hδ⟩ := CuspRoute.schedule_radius T.scalar
  exact schedule_finite T loss band K hK R hR hδ

end SectionConjecture.LogBound.TorusSelection.Coverage
