import SectionConjecture.LogBound.PriceChange.SeedColumns
import SectionConjecture.LogBound.LeafLinks.Dyadic
import SectionConjecture.LogBound.LeafTemplates.JointDisplay
import SectionConjecture.LogBound.BoundaryCosts.Link

/-!
# The single reference leaf of a sampled pair

Trcal 153–189 and trmean 53–88. The joint cast used to read the
original distance also provides the sole reference of the digit
design. Its widths come from the ray and the two ancillary
expressions, in that order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts Schanuel.ThermalPrice
open PriceBounds BoundaryCosts.Physical SurfaceEnergy.JetCost
open JointPlan Flags ProductDisks PassiveWindows LeafTemplates
open scoped Alphabet Grid

local instance referenceSky : InterpolationSystem := recovery.sky

/-- Widths in units of the selected thermal scale, before the
leading origin digit is added by the paired design. -/
def jointWidths (ray left right : ResidueForm) (_ : Unit) : List ℝ :=
  heat 1 ray ++ (heat 1 left ++ heat 1 right)

theorem jointWidths_nonneg (ray left right : ResidueForm) (j : Unit) :
    ∀ u ∈ jointWidths ray left right j, 0 ≤ u :=
  joint_nonneg zero_le_one ray left right

theorem jointWidths_scale (k : ℝ) (ray left right : ResidueForm) (j : Unit) :
    heat k ray ++ (heat k left ++ heat k right) =
      (jointWidths ray left right j).map (k * ·) :=
  widths_scale k (.known .one (.tensor ray (.tensor left right)))

open OAI.AlgebraicGeometry.ZilberPink.Grid (ScaleCap)

section Ray

variable [OriginalSpaceLaws] {k α ε : ℝ} {w : Regime}
    {c : GateScale k} [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {s : Seeds I M w α}

private theorem expr_cast {D E : ℝ} (h : D = E) (e : CentreTest s ε D = CentreTest s ε E)
    (t : CentreTest s ε E) : (Eq.mpr e t).expr = t.expr := by
  subst E
  rfl

variable {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z]
    {x z : c.fuel.A Z} (l : Link s x ε) {n t : ℕ} (hr : ProbeReadings.AtDepth n t z)

/-- Undoing the shared shift in the distance comparison changes
the reading index. It leaves the chosen restriction charts intact. -/
theorem link_reference_expr :
    (l.test hr).expr = .perm l.e.toEquiv (hr.choose.expr (0 + s.J) (t * ScaleCap.width)) := by
  unfold Link.test
  dsimp only
  refine (expr_cast ?_ _ _).trans ((expr_cast ?_ _ _).trans rfl)
  · rw [← c.fuel.A.dist_shift_shift x z (-ScaleCap.l)]
  · have he : c.fuel.A.shift z (-ScaleCap.l) =
        hr.choose.ray c.fuel.A 0 (t * ScaleCap.width) := by
      have hz : hr.choose.ray c.fuel.A ScaleCap.l (t * ScaleCap.width) = z := hr.choose_spec.2
      exact (congrArg (fun w => c.fuel.A.shift w (-ScaleCap.l)) hz.symm).trans
        (by rw [FlagMetric.RayCharts.shift_ray, add_neg_cancel])
    rw [he]

/-- The form is common to all quotient charts at the given depth
and time. The base temperature is the recentering depth. -/
theorem link_reference_form :
    (l.test hr).expr.form = .perm (FlagMetric.RayCharts.form s.J (t * ScaleCap.width) n) := by
  rw [link_reference_expr, SeedExpr.form, FlagMetric.RayCharts.expr_form,
    hr.choose_spec.1, zero_add]

end Ray

variable [OriginalSpaceLaws] {k α ε e V : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {M : ℕ → Reg ℕ} {s : Seeds I M w α}
    (p : SamplingData (a := a) s e) (cal : WindowCalendar w k e)
    {r n : ℕ} {b : (fest I M).Cast} (hb : b.n = r + 3) (φ : Phases n) (disk : s.Disk b)
    (q : CentreTest s ε V) (A : Installed ((p.sample cal r b hb φ).chart disk) r ε V)
    (href : A.ref = JointCast.warm (fest I M) (fest I s.M') s.d s.d' b.n q.expr)

include href in
/-- The installed reference supplied by `CentreTest.paid` works for
the actual two mode schedules at the given cast. -/
theorem seed_reference_display (j : Unit) :
    Displays A.ref ((jointWidths q.expr.form s.d.anc.form s.d'.anc.form j).map (k * ·)) := by
  rw [href, ← jointWidths_scale]
  exact joint_display (fest I M) (fest I s.M') s.d s.d' b.n q.expr

include href in
/-- The one leaf, with no clipping and no mode insertion yet, evaluates
to the exact input of `Columns.placed`. Thus the later tray extensions
use the same point as the paid distance comparison. -/
theorem seed_reference_value :
    (SignalTerms.Tree.leaf ()).value (fun _ =>
      (JointCast.warm (fest I M) (fest I s.M') s.d s.d' b.n q.expr).toCell) = A.ref.toCell := by
  rw [href]
  rfl

/-- Only the entry of the scalar schedule at the chosen replica
matters for the register. -/
theorem scalar_table_at {N : ℕ → Reg ℕ} (h : s.M' b.n = N b.n) :
    (fest I s.M').table b.n (s.Y' × s.d'.W) s.d'.pile =
      (fest I N).table b.n (s.Y' × s.d'.W) s.d'.pile :=
  congrArg (fun v => (fest I (fun _ => v)).table b.n (s.Y' × s.d'.W) s.d'.pile) h

include href in
/-- After the canonical identification of the scalar tables, any
schedule with the same entry gives exactly the installed point. -/
theorem seed_reference_schedule {N : ℕ → Reg ℕ} (h : s.M' b.n = N b.n) :
    cast (congrArg (fun Y => Hall a.c.pod.C
        ((fest I M).table b.n (s.Y × s.d.W) s.d.pile ◇ Y))
      (scalar_table_at (s := s) (b := b) h)) A.ref =
      JointCast.warm (fest I M) (fest I N) s.d s.d' b.n q.expr := by
  apply eq_of_heq
  refine (cast_heq _ _).trans ((heq_of_eq href).trans ?_)
  let point := fun v : Reg ℕ =>
    JointCast.warm (fest I M) (fest I (fun _ => v)) s.d s.d' b.n q.expr
  have hh (v w : Reg ℕ) (e : v = w) : HEq (point v) (point w) := by
    subst w
    rfl
  exact hh _ _ h

/-- In particular, pointwise agreement with the melody schedule
supplies the scalar warmth used by `transport_inputs`. -/
theorem seed_scalar_warm_at {η : ℝ} (h : s.M' b.n = melodies k η b.n) :
    ((p.sample cal r b hb φ).chart disk).Y.post.Warm := by
  change ((fest I s.M').table b.n (s.Y' × s.d'.W) s.d'.pile).post.Warm
  rw [scalar_table_at (s := s) (b := b) (N := melodies k η) h]
  exact LeafLinks.table_warm (c := a.c) I η b.n _ _

variable {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z]
    {x z : a.c.fuel.A Z} (l : Link s x ε) {depth t : ℕ}
    (hr : ProbeReadings.AtDepth depth t z)

/-- A common unit-scale list works across markings using the same
ray time, depth, shift and ancillary recipes. Take `fun _ => A.ref`
for the Hall family in `transport_inputs`. -/
theorem link_reference_display {J : ℝ} {left right : ResidueForm}
    (hJ : s.J = J) (hl : s.d.anc.form = left) (hr' : s.d'.anc.form = right)
    (B : Installed ((p.sample cal r b hb φ).chart disk) r ε
      (dist x z / (ScaleCap.width * √(Real.log k))))
    (hB : B.ref = JointCast.warm (fest I M) (fest I s.M') s.d s.d' b.n (l.test hr).expr)
    (j : Unit) :
    Displays B.ref ((jointWidths (FlagMetric.RayCharts.form J (t * ScaleCap.width) depth)
      left right j).map (k * ·)) := by
  have h := seed_reference_display p cal hb φ disk (l.test hr) B hB j
  rw [link_reference_form, hJ, hl, hr'] at h
  exact h

end
end SectionConjecture.LogBound.PriceChange
