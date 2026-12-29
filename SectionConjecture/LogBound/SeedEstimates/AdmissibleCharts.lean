import SectionConjecture.LogBound.SeedEstimates.RequestLift
import SectionConjecture.LogBound.SeedEstimates.LivePlan

/-!
# The actual charts of all selected ordinary inputs

For #2721. The two arms start with the detector's gauge and pass.
A further refinement keeps the same coefficients on the face and
extends their evaluation map. This constructs charts for every
occurrence of the live table, including repetitions.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period SeedCategory GenericArcs Pivot FlagRealization
open scoped Classical LaurentSeries

section
variable [Tangent.Current] {H J : Hall} {n : FI} {Y : HodgeEstimate n}
    {j : EmbeddingReturn H → EmbeddingReturn Y.B.D}
    (g : GaugeAt (fun p : EmbeddingReturn H => H.eval p.y) Y j) (f : Pass J H)

/-- Keep the adapted gauge and precompose each return with this pass. -/
private def laterGauge : GaugeAt (fun p : EmbeddingReturn J => J.eval p.y)
    Y (fun p => j (p.pass f)) where
  f := f.ψ.comp g.f
  returnAt p := by
    rw [← g.returnAt (p.pass f)]
    change _ = (H.eval (f.lift p.y)).comp g.f
    rw [Pass.eval_lift]
    rfl
  g := g.g
  e := g.e
  original := g.original
  adapted := g.adapted
  unit := g.unit.map f.ψ.mapMatrix

private def laterFormula (b : Formula g) : Formula (laterGauge g f) :=
  ⟨b.frame, b.conn⟩

private theorem laterArc (b : Formula g) (i : Y.ι) (a : H.A) :
    (fun (K : Type) [Field K] (φ : J.A →+* K) =>
      faceArc b.frame (b.conn i) g.f i a g.e K (φ.comp f.ψ)) =
    faceArc (laterFormula g f b).frame ((laterFormula g f b).conn i)
      (laterGauge g f).f i (f.ψ a) (laterGauge g f).e := by
  funext K _ φ
  unfold faceArc chartArc
  congr 1
  all_goals
    first
    | rfl
    | apply Matrix.ext
      intro x y
      simp only [Matrix.map_apply, MvPolynomial.map_map]
      rfl

private theorem pair_of_arcs (b : Formula g) (i k : Y.ι) (a t : H.A)
    {W V : ∀ (K : Type) [Field K], (H.A →+* K) → FormalTransport K n}
    (hW : W = faceArc b.frame (b.conn i) g.f i a g.e)
    (hV : V = faceArc b.frame (b.conn k) g.f k t g.e) :
    Nonempty (Seed.Charts (fun p : EmbeddingReturn H => H.eval p.y) (Seed.pair n Y j W V)) := by
  subst W V
  exact ⟨.pair b i k a t⟩

variable {B : EmbeddingReturn H → PointComparison n}
    {F : ∀ (K : Type) [Field K], (H.A →+* K) → ModuleFlag K⸨X⸩ n}
    {s : Seed H.A (EmbeddingReturn H) n B F}

/-- Both rays are changed by the same map, before either is evaluated. -/
theorem Seed.Charts.later (c : Seed.Charts (fun p : EmbeddingReturn H => H.eval p.y) s)
    (f : Pass J H) :
    Nonempty (Seed.Charts (fun p : EmbeddingReturn J => J.eval p.y) (s.pullMarked f)) := by
  induction c with
  | @pair n Y j g b i k a t =>
    exact pair_of_arcs (laterGauge g f) (laterFormula g f b) i k (f.ψ a) (f.ψ t)
      (laterArc g f b i a) (laterArc g f b k t)
  | unit => exact ⟨.unit⟩
  | plus _ _ ha hb => exact ⟨.plus ha.some hb.some⟩
  | tensor _ _ ha hb => exact ⟨.tensor ha.some hb.some⟩
  | dual _ ha => exact ⟨.dual ha.some⟩

end

namespace Ordinary

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d D : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

/-- The selection in the ordinary generation proof suffices at every
refinement and for all tensor and dual nodes within an input. -/
theorem Derivation.seed_charts {u : Input D.1.A (EmbeddingReturn D.1)}
    (h : Derivation d B.selection D u) :
    Nonempty (Seed.Charts (fun p : EmbeddingReturn D.1 => D.1.eval p.y) u.seed) := by
  induction h with
  | pair i r axis reg sel =>
    obtain ⟨sel⟩ := sel
    obtain ⟨_, adapt, unit, _⟩ := sel.witnesses
    exact r.has_charts adapt unit
  | unit => exact ⟨.unit⟩
  | @pull D E _ i _ ih =>
    exact ih.some.later (Desk.arrow (show D.1 ≤ E.1 from i))
  | dual _ ih => exact ⟨.dual ih.some⟩
  | tensor _ _ a b => exact ⟨.tensor a.some b.some⟩

/-- No additional chart input is needed by the column formulas or the
comparison of the live table at marked points. -/
theorem LivePlan.onChart (s : LivePlan (admissible d B.selection) D) :
    ∀ u ∈ s.plan.inputs, u.seed.OnChart := by
  intro u hu
  exact (s.allowed u hu).some.seed_charts.some.onChart

/-- Use the actual enumeration of input occurrences of this live plan. -/
def LivePlan.charts (s : LivePlan (admissible d B.selection) D)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Function.Surjective π) :
    (s.table π onto).Charts s.plan where
  exhibits := s.exhibits π onto
  atInput i := ((s.allowed _ (List.get_mem _ i)).some.seed_charts).some

end Ordinary
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
