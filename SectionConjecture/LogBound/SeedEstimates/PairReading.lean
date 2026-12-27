import SectionConjecture.LogBound.SeedEstimates.CompactMarks
import SectionConjecture.LogBound.SeedEstimates.RequestLift
import SectionConjecture.LogBound.SeedEstimates.DetectorRoot
import SectionConjecture.LogBound.SeedEstimates.DisplacedLeaf
import SectionConjecture.LogBound.SeedEstimates.ChartPass

/-!
# Reading the paired chart at its original marked return

For #2721 and #3672, trperiod 1148–1155. Multiplication by the
comparison at the centre returns the two horizontal frames to their
Betti coordinates. In the second factor the inverse transpose is taken
after returning to those coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period FlagInterpolation
open scoped Classical Kronecker

variable [Tangent.Current] {n : FI} {Y : HodgeEstimate n} {d : ℕ}

private theorem restore (y : Y.B.D.Mark) (a : Y.ι → ℂ) (z : ℂ) :
    (glTens (Y.c.P y, glDual (Y.c.P y))).val *
        (horizontalLeg Y y a z ⊗ₖ ((horizontalLeg Y y 0 z)⁻¹)ᵀ) =
      legFrame Y y a z ⊗ₖ ((legFrame Y y 0 z)⁻¹)ᵀ := by
  rw [glTens_val, glDual_val, GeneralLinearGroup.coe_inv, ← mul_kronecker_mul,
    ← transpose_mul, ← Matrix.mul_inv_rev, period_horizontalLeg, period_horizontalLeg]

private theorem read_pair (h : Y.Good d) {u : ℝ} {y : Y.B.D.Mark}
    (r : Y.Ready y u) {a : Y.ι → ℂ} (ha : ‖a‖ ≤ Real.exp u)
    {z : ℂ} (hz : ‖z‖ < Real.exp (-(Y.K * u)))
    (hu : IsUnit (legFrame Y y a z)) (hv : IsUnit (legFrame Y y 0 z)) :
    push (legFrame Y y a z ⊗ₖ ((legFrame Y y 0 z)⁻¹)ᵀ)
      (std (fun i : n.α × n.α => Y.e i.1 - Y.e i.2)) =
      ModuleFlag.tensor (Y.hodge (Y.walk y a z)) (dualF (Y.hodge (Y.walk y 0 z))) := by
  have h₀ : ‖(0 : Y.ι → ℂ)‖ ≤ Real.exp u := by simpa using (Real.exp_pos u).le
  rw [HodgeEstimate.hodge, HodgeEstimate.hodge,
    Displaced.hodge_legFrame h r ha hz, Displaced.hodge_legFrame h r h₀ hz]
  change _ = (framed hu.unit.val Y.e).tensor (dualF (framed hv.unit.val Y.e))
  rw [dual_framed, tensor_framed]
  simp only [glTens_val, glDual_val, GeneralLinearGroup.coe_inv, IsUnit.unit_spec,
    sub_eq_add_neg, Pi.neg_apply]
  rfl

variable {X : SystemData} {H : Hall} {w : DetectorData X Y} {f : Pass H X.X.H}
    {a : Y.ι} {c : H.A} (r : Ray w f a c)

/-- The two flags of the walk are read on one disc for the entire compact
set of centres. The slope can vary with the return. -/
theorem Ray.read_walk (h : Y.Good d) (unit : IsUnit (f.ψ (denominator w)))
    (W : Set H.Mark) (hc : IsCompact W) (hs : ∀ x ∈ W, (w.j.comp f).lift x ∈ Y.S) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (p : EmbeddingReturn H), p.y ∈ W → ∀ z : ℂ, ‖z‖ < ρ →
      let x := (w.give (p.pass f)).y
      let v : Y.ι → ℂ := Pi.single a (H.eval p.y c)
      let Q : Matrix (n.α × n.α) (n.α × n.α) ℂ := (r.input.shot p).P.val
      push (Q * pairedLegs w f a c p z)
        (std (fun i : n.α × n.α => Y.e i.1 - Y.e i.2)) =
        ModuleFlag.tensor (Y.hodge (Y.walk x v z)) (dualF (Y.hodge (Y.walk x 0 z))) := by
  obtain ⟨u, _, hr, ha⟩ := uniform_window h unit a c W hc hs
  obtain ⟨R, pos, _, leg⟩ := legFrame_uniform_ball h u
  refine ⟨min R (Real.exp (-(Y.K * u))), lt_min pos (Real.exp_pos _), ?_⟩
  intro p hp z hz
  let y := (w.j.comp f).lift p.y
  let v : Y.ι → ℂ := Pi.single a (H.eval p.y c)
  have h₀ : ‖(0 : Y.ι → ℂ)‖ ≤ Real.exp u := by simpa using (Real.exp_pos u).le
  have hR := (lt_min_iff.mp hz).1
  change push ((glTens (Y.c.P y, glDual (Y.c.P y))).val *
    (horizontalLeg Y y v z ⊗ₖ ((horizontalLeg Y y 0 z)⁻¹)ᵀ)) _ = _
  rw [restore]
  exact read_pair h (hr _ hp) (ha _ hp) (lt_min_iff.mp hz).2
    (leg y (hr _ hp) v (ha _ hp) z hR).2.1 (leg y (hr _ hp) 0 h₀ z hR).2.1

/-- Fix one chart of the original pair. The numerical estimate may be
chosen separately for each compact window containing the marked returns. -/
theorem Ray.presents_walk [HodgeMetric.Rules]
    (adapt : Y.V.Adapts Y.g Y.e) (unit : IsUnit (f.ψ (denominator w)))
    {windows : Set (EmbeddingReturn H) → Prop}
    (cover : ∀ V, windows V → ∃ W : Set H.Mark, IsCompact W ∧ (∀ p ∈ V, p.y ∈ W) ∧
      ∃ (S : Set Y.B.D.Mark) (k' d : ℕ),
        ({ Y with S := S, K := k' } : HodgeEstimate n).Good d ∧
        ∀ x ∈ W, (w.j.comp f).lift x ∈ S) :
    r.input.Presents (fun p => H.eval p.y) windows (fun p z =>
      let x := (w.give (p.pass f)).y
      let v : Y.ι → ℂ := Pi.single a (H.eval p.y c)
      ModuleFlag.tensor (Y.hodge (Y.walk x v z)) (dualF (Y.hodge (Y.walk x 0 z)))) := by
  obtain ⟨l, deg, bounds⟩ := r.detector_chart_on adapt unit (Fintype.equivFin n.α)
    (Fintype.equivFin _).symm
  refine ⟨l, ?_⟩
  intro V hv
  obtain ⟨W, hc, hw, S, k', d, h, hs⟩ := cover V hv
  let Y' : HodgeEstimate n := { Y with S := S, K := k' }
  let w' : DetectorData X Y' := { j := w.j, π := w.π, u := w.u, t := w.t, dec := w.dec }
  let r' : Ray w' f a c := ⟨r.line, r.init, r.constants, r.along, r.fixed⟩
  obtain ⟨ρ, hρ, read⟩ := r'.read_walk h unit W hc hs
  refine ⟨pairedLegs w f a c, ρ, hρ, bounds S k' d h W hc hs V hw, ?_⟩
  intro p hp z _ hz
  have hd : l.deg = fun i : n.α × n.α => Y.e i.1 - Y.e i.2 :=
    funext fun ⟨i,j⟩ => deg i j
  rw [hd]
  exact read p (hw p hp) z hz

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport Period

universe z v

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d E : Subtype P} {N : Generators d} {B : Tests N}

/-- The selected pair on the terminal desk. Only the projected centres
need a compact cover in the range of the later numerical estimate. -/
theorem PairRequest.presents_on [HodgeMetric.Rules] (q : PairRequest B E)
    {windows : Set (EmbeddingReturn E.1) → Prop}
    (cover : ∀ V, windows V → ∃ W : Set q.D.1.Mark, IsCompact W ∧
      (∀ p ∈ V, (q.chain.back p).y ∈ W) ∧ ∃ (S : Set q.Y.B.D.Mark) (k m : ℕ),
        ({ q.Y with S := S, K := k } : HodgeEstimate q.n).Good m ∧
        ∀ x ∈ W, (q.w.j.comp q.f).lift x ∈ S) :
    q.input.Presents (Plan.evaluations E.1) windows (Requests.Assembly.pair.{z,v} q).walk := by
  let projected := fun T => ∃ V, windows V ∧ q.chain.back '' V = T
  obtain ⟨_, adapt, unit, _⟩ := q.selected.witnesses
  apply q.present_walk (windows := projected) (fun V hv => ⟨V, hv, rfl⟩)
  apply q.ray.presents_walk adapt unit
  rintro _ ⟨V, hv, rfl⟩
  obtain ⟨W, hc, hw, rest⟩ := cover V hv
  refine ⟨W, hc, ?_, rest⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hw p hp

omit [Tangent.Current] in
/-- A compact cover of the terminal marks also covers, after projection,
all the old marks. The arrows are followed in their original order. -/
theorem RefinementChain.compact_cover {D : Subtype P} (l : RefinementChain D E)
    (V : Set (EmbeddingReturn E.1))
    (hc : ∃ U : Set E.1.Mark, IsCompact U ∧ ∀ p ∈ V, p.y ∈ U) :
    ∃ W : Set D.1.Mark, IsCompact W ∧ ∀ p ∈ V, (l.back p).y ∈ W := by
  induction l with
  | nil => exact hc
  | @step D E F i r ih =>
    let f := Desk.arrow (show D.1 ≤ E.1 from i)
    obtain ⟨W, hw, hp⟩ := ih V hc
    exact ⟨f.lift '' W, hw.image f.lift.continuous, fun p h => ⟨_, hp p h, rfl⟩⟩

/-- One chart for all compact families of returns. Only the existence
of later numerical estimates on finite sets of placements is needed. -/
theorem PairRequest.presents_compact [HodgeMetric.Rules] (q : PairRequest B E)
    (later : ∀ S : Set q.Y.B.D.Mark, HodgeMetric.Window S → ∃ k m : ℕ,
      ({ q.Y with S := S, K := k } : HodgeEstimate q.n).Good m)
    {windows : Set (EmbeddingReturn E.1) → Prop}
    (compact : ∀ V, windows V → ∃ U : Set E.1.Mark, IsCompact U ∧ ∀ p ∈ V, p.y ∈ U) :
    q.input.Presents (Plan.evaluations E.1) windows (Requests.Assembly.pair.{z,v} q).walk := by
  apply q.presents_on
  intro V hv
  obtain ⟨W, hc, hw⟩ := q.chain.compact_cover V (compact V hv)
  let f := (q.w.j.comp q.f).lift
  obtain ⟨k, m, h⟩ := later (f '' W) (window_of_compact q.Y.B _ (hc.image f.continuous))
  exact ⟨W, hc, hw, _, k, m, h, fun x hx => ⟨x, hx, rfl⟩⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
