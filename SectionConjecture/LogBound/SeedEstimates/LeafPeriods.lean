import SectionConjecture.LogBound.SeedEstimates.DetectorPeriod
import SectionConjecture.LogBound.SeedEstimates.PairReading

/-!
# Both period bounds at every ordinary input

For #2721 and #3672, trperiod 1148–1155. Push the terminal compact set
to the original marked desk and use the selected gauge on that image.
The zero arm uses the period of exactly the same mark as the moving arm.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree
open scoped LaurentSeries Kronecker

section
variable {P : Type} {m n : FI} {X : P → PointComparison m} {Y : P → PointComparison n}
    {W : Set P}

private theorem bound_dual (hx : PeriodBound X W) :
    PeriodBound (n := m) (fun p => (X p).dual) W := by
  obtain ⟨C, hc⟩ := hx
  refine ⟨C, fun p hp i j => ?_⟩
  exact ⟨(hc p hp j i).2, (hc p hp j i).1⟩

private theorem bound_tensor (hx : PeriodBound X W) (hy : PeriodBound Y W) :
    PeriodBound (n := FI.of (m.α × n.α)) (fun p => (X p).tensor (Y p)) W := by
  obtain ⟨A, hA⟩ := hx
  obtain ⟨B, hB⟩ := hy
  refine ⟨A * B, ?_⟩
  rintro p hp ⟨i,j⟩ ⟨u,v⟩
  obtain ⟨a, a'⟩ := hA p hp i u
  obtain ⟨b, b'⟩ := hB p hp j v
  constructor
  · change ‖(X p).P.val i u * (Y p).P.val j v‖ ≤ A * B
    rw [norm_mul]
    exact mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a)
  · change ‖(X p).P⁻¹.val i u * (Y p).P⁻¹.val j v‖ ≤ A * B
    rw [norm_mul]
    exact mul_le_mul a' b' (norm_nonneg _) ((norm_nonneg _).trans a')

end

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d E : Subtype P} {N : Generators d} {B : Tests N}

/-- Both period matrices of the pair use the same compact family, with
the bound chosen after projecting back through the prescribed passes. -/
theorem PairRequest.period_bound [HodgeMetric.Rules] (q : PairRequest B E)
    (W : Set E.1.Mark) (hc : IsCompact W) :
    PeriodBound q.input.shot {p | p.y ∈ W} := by
  let V := {p : EmbeddingReturn E.1 | p.y ∈ W}
  obtain ⟨U, hu, sub⟩ := q.chain.compact_cover V ⟨W, hc, fun _ hp => hp⟩
  let f := (q.w.j.comp q.f).lift
  obtain ⟨k, m, good, _⟩ :=
    q.good_window (window_of_compact q.Y.B (f '' U) (hu.image f.continuous))
  let w : DetectorData q.X (q.onWindow (f '' U) k) :=
    { j := q.w.j, π := q.w.π, u := q.w.u, t := q.w.t, dec := q.w.dec }
  have unit : IsUnit (q.f.ψ (Detector.denominator w)) := q.selected.witnesses.2.2.1
  let y : EmbeddingReturn q.D.1 → q.D.1.Mark := fun p => p.y
  have onto : Function.Surjective y := fun t => ⟨⟨t, t, RingHom.id _, rfl⟩, rfl⟩
  have compact : IsCompact (y '' (y ⁻¹' U)) := by
    rw [Set.image_preimage_eq U onto]
    exact hu
  obtain ⟨C, hC⟩ := Detector.shot_bounds (w := w) (f := q.f) good unit (y ⁻¹' U) compact
    (fun p hp => ⟨p.y, hp, rfl⟩)
  have bound : PeriodBound (n := q.n) (fun p => q.Y.shot (q.mark p)) V :=
    ⟨C, fun p hp => hC (q.chain.back p) (sub p hp)⟩
  rw [q.input_eq]
  exact bound_tensor bound (bound_dual bound)

/-- A separate pair of bounds at each actual occurrence of the ordered plan. -/
theorem Requests.period_bounds [HodgeMetric.Rules]
    {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (T : Type) [Field T], (E.1.A →+* T) → ModuleFlag T⸨X⸩ i}
    (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s)
    (W : Set E.1.Mark) (hc : IsCompact W) (x : p.tree.Code) :
    PeriodBound (p.tree.input x).2.shot {v | v.y ∈ W} := by
  have diag (i j : Unit) : ‖(1 : Matrix Unit Unit ℂ) i j‖ ≤ 1 := by
    cases i
    cases j
    simp
  refine Requests.induct_code (B := B)
    (fun s (_ : Requests.{0,0} B E s) => PeriodBound s.shot {v | v.y ∈ W})
    (fun q => q.period_bound W hc) ?_ (fun _ _ a => bound_dual a)
    (fun _ _ _ _ a b => bound_tensor a b) p h x
  exact ⟨1, fun _ _ i j => ⟨diag i j, diag i j⟩⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
