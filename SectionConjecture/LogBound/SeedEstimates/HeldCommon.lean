import SectionConjecture.LogBound.SeedEstimates.HeldPolygon
import SectionConjecture.LogBound.TraceCharts.PolygonDeskTests
import SectionConjecture.LogBound.TorusExpansion.CommonPolygonArguments

/-!
# The held common reading on a loop in the desk neighbourhood

Request one compact control on the torus slots and the finite tests
for the open set. The starting centre uses half the tolerance. At
the midpoint the lift reads the held powers, and the zero argument
at the end returns the base to the original centre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open SAV AV Vertical TorusCharts PeriodFlags Division
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.RankCircuits.EC
open VolumeComparison Puiseux Arith HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver MovingGates Specialize TraceCharts
open TorusExpansion PriceChange.RoleSlots Filter Topology
open Real (exp)
open scoped Classical

attribute [local instance] JetChart.atCentreAlgebra

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {O : OriginChart G} {n : ℕ} {W : Vertical.Universal G n}
    {s : W.family.Normalized O} {U : ScalarOpen W.family} {T : W.family.B k}
    (a : U.At T) {K : IntermediateField ℚ ℂ} {D₀ : Desk K} {h d R : ℕ}
    (dim : h = n + (Vertical.model G).dim)
    {H : FlagData K h} {t : FrameData H d R} (c : JetChart t D₀)
    (M : (U.atCentre a).Pullback s) {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    (ι : D₀.A →+* A)
    (entry_eq : ∀ j, ι (c.entry (.inl j)) =
      algebraMap (Localization.Away U.h) A ((U.atCentre a).y (finCongr dim j)).val)

include entry_eq

local notation "Pt" => Sol (algebraMap ℤ ℂ)

variable [Algebra.Etale (Localization.Away M.d) (M.Cover A)]
    {k₁ R₁ I Z Y : Type} [Field k₁] [CommRing R₁] [Algebra (MvPolynomial I k₁) R₁]
    [Algebra.Etale (MvPolynomial I k₁) R₁] [Fintype I] [Fintype Z] [TopologicalSpace Y]

set_option maxHeartbeats 400000 in
/-- The cutoff precedes the sheet, the belt, the held coordinates and
the choice of neighbourhood satisfying the finite tests. All lifts
from the supplied point have the same physical desk reading. -/
theorem eventually_held_common [iS : Algebra ℤ (Localization.Away M.d)]
    (incl : (M.Cover A) →+* R₁) (F : Finset (Localization.Away M.d))
    (x : Y → R₁ →+* ℂ) {P : Set Y} (hP : IsCompact P)
    (hx : ∀ a, ContinuousOn (fun t => x t a) P) (η : I → Option Z)
    {tol r : ℝ} (htol : 0 < tol) (hr : 0 < r) :
    ∀ᶠ κ : ℝ in atTop, ∀ (q₀ : R₁ →+* qbar) (l : Receiver.Lift k₁ q₀ η)
      (τ : qbar →+* ℂ), (∃ t ∈ P, τ.comp q₀ = x t) →
    ∀ {b : (Localization.Away M.d) →+* ℂ} (o : Sol b (M.Cover A)), (τ.comp q₀).comp incl = o.toRingHom →
    ∀ (ψ : k →+* ℂ), (∀ y ∈ F, dist (b y) (ψ (M.zeroPoint y)) < tol / 2) →
    ∀ {α charge cap : ℝ} {Δ : Type} [Fintype Δ] {o₁ n₁ r₁ : ℕ}
      (belt : BeltAxes Δ o₁ n₁ r₁ α charge)
      (s₁ : ℝ) (j₀ : Z ↪ Δ) (ξ : Arc Δ → Circle) (σ₀ κ₀ : ℂ),
      belt.dep.Sm.val ≤ cap * κ → cap + 4 ≤ belt.dep.delta.val →
    ∀ E : IntermediateField ℚ qbar,
    let e := belt.ord.common (Δ := Δ)
    let depth := belt.dep.common (Δ := Δ) κ s₁
    let u := Axes.common E e (fun j => perturb (j₀ j)) (fun j => perturb_free (j₀ j))
    let w := holdSample axes σ₀ κ₀ (tint e depth (ξ ∘ shared))
    ∀ (V : Set D₀.Mark) (W₀ : Set (Pt (Localization.Away M.d))),
      (∀ z : Pt (Localization.Away M.d), (∀ y ∈ F, dist (z y) (ψ (M.zeroPoint y)) < tol) → z ∈ W₀) →
    ∃ g : C(unitInterval, W₀), (g 0).val.toRingHom = b ∧ (g 1).val.toRingHom = b ∧
      ∀ (m : C(unitInterval, D₀.Mark)) (q : unitInterval → (M.Cover A) →+* ℂ),
        (∀ y, Continuous fun v => q v y) → q 0 = o.toRingHom →
        (∀ v, (q v).comp (algebraMap (Localization.Away M.d) (M.Cover A)) = (g v).val.toRingHom) →
        (∀ v, D₀.eval (m v) = (q v).comp ((M.fromSpread A).comp ι)) →
        (∀ v, m v ∈ V) →
        c.Held V r (belt.dep.Sm.val + κ)
          (fun y => eval τ w (l.read u (incl (M.fromSpread A (ι y))))) m := by
  obtain rfl : Ring.toIntAlgebra (Localization.Away M.d) = iS := Subsingleton.elim _ _
  letI : Algebra ℤ (Localization.Away M.d) := Ring.toIntAlgebra _
  let coords : Fin h → (Localization.Away M.d) := fun i => ((M.values.reindex (finCongr dim)).coord i).val
  obtain ⟨B, hB, control⟩ := Receiver.compact_control (k := k₁) x hP hx η
    (polygonEntries incl F coords)
  have small : ∀ᶠ κ : ℝ in atTop, exp (-κ) < min (tol / 2) r :=
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds (lt_min (half_pos htol) hr))
  filter_upwards [eventually_gt_atTop (0 : ℝ), small,
    eventually_ge_atTop (B + 11 + geo (fun _ : Z => 1) (fun _ => 1))] with κ hk tiny slope
  intro q₀ l τ hit b o origin ψ offset α charge cap Δ _ o₁ n₁ r₁ belt s₁ j₀ ξ σ₀ κ₀
    ceiling reserve E e depth u w V W₀ near
  obtain ⟨ctl, le⟩ := control q₀ l τ hit
  obtain ⟨hw, he, hed, hd, smallArg, close, whole, tail⟩ :=
    belt_common_polygon_arguments hk hB slope belt s₁ j₀ ξ σ₀ κ₀ ceiling reserve E τ
  have depthEq : exp (-(belt.dep.Sm.val / κ * κ + κ)) = exp (-(belt.dep.Sm.val + κ)) := by
    rw [div_mul_cancel₀ _ hk.ne']
  have room : exp (-(belt.dep.Sm.val + κ)) < min (tol / 2) r :=
    (Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_left belt.dep.Sm.property.le))).trans_lt tiny
  have test := polygon_common_near (x := ψ.comp M.zeroPoint) o near offset
    ((whole.trans_eq depthEq).trans (lt_min_iff.mp room).1.le)
  have paid := tail.trans_eq depthEq
  obtain ⟨g, start, _, finish, held⟩ :=
    held_polygon a dim c M ι entry_eq l ctl τ u le hw he hed hd smallArg (0 : Z → ℂ) close
      incl origin F (polygonEntries.hits incl F coords) (polygonEntries.slots incl F coords)
      test V hr (paid.trans_lt (lt_min_iff.mp room).2) paid
  have base : o.toRingHom.comp (algebraMap (Localization.Away M.d) (M.Cover A)) = b := RingHom.ext fun y => o.commutes y
  refine ⟨g, start.trans base, ?_, held⟩
  refine RingHom.ext fun y => ?_
  change (g 1).val y = b y
  rw [finish, TaylorPoint.eval_zero_point, l.constant]
  exact (RingHom.congr_fun origin (algebraMap (Localization.Away M.d) (M.Cover A) y)).trans (o.commutes y)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
