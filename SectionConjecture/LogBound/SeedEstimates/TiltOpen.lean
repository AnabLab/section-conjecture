import SectionConjecture.LogBound.PeriodFlags.ShiftedFlag
import SectionConjecture.LogBound.PeriodFlags.TiltCold
import SectionConjecture.LogBound.SeedEstimates.JetRowsAt

/-!
# Specialization of the Tate-shifted active flag

For #2720. The ordinary jet chart still gives the rows of all the
nontrivial steps. The shift acts on the step index, and the constant
Tate factor in the period matrix preserves every complex subspace.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period FlagRealization PeriodFlags Matrix SeedCategory.Pivot
open FlagInterpolation (push)
open scoped LaurentSeries

/-- A change of indices preserves the column tests and their finiteness. -/
private theorem shifted_columns {A I : Type} [CommRing A] {G : FlagFamily A I}
    (h : FiniteSteps G ∧ ∀ j, HasColumns G j) (r : ℤ) :
    FiniteSteps (fun L _ φ => (G L φ).shift r) ∧
      ∀ j, HasColumns (fun L _ φ => (G L φ).shift r) j := by
  obtain ⟨⟨U, hU, key, same⟩, cols⟩ := h
  refine ⟨⟨U, hU, fun k => key (k - r), ?_⟩, fun j => cols (j - r)⟩
  intro i j hij L _ φ
  exact same (i - r) (j - r) hij φ

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {h d R : ℕ} {T : FlagData K h} {t : FrameData T d R}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)}

set_option maxHeartbeats 400000 in
/-- The shifted flag specializes to the shifted ordinary chart on one
principal open, with the same denominator for all steps and fields. -/
theorem CentralPlan.shifted_jet_open (p : CentralPlan ok D Y (shiftedFlag T d R) s)
    (charts : ∀ u ∈ s.plan.inputs, u.seed.OnChart) (c : JetChart t D.1) :
    ∃ a : D.1.A, a ≠ 0 ∧ ∀ {L : Type} [Field L] (φ : D.1.A →+* L),
      φ a ≠ 0 → p.evaluate φ = (c.target φ).shift (R : ℤ) := by
  have : IsNoetherianRing D.1.A := Algebra.FiniteType.isNoetherianRing D.1.E D.1.A
  obtain ⟨hp, cp⟩ := p.columns charts
  obtain ⟨hc, cc⟩ := shifted_columns c.columns (R : ℤ)
  have same : p.family K D.1.val = (c.family K D.1.val).shift (R : ℤ) := by
    change (p.evaluate D.1.val).vecScale (algebraMap K K⸨X⸩) =
      ((c.target D.1.val).shift (R : ℤ)).vecScale (algebraMap K K⸨X⸩)
    rw [p.generic, c.generic, shiftedFlag]
  obtain ⟨a, ha, eq⟩ := hp.agree_on_open hc cp cc D.1.val D.1.inj same
  refine ⟨a, (map_ne_zero_iff _ D.1.inj).mp ha, ?_⟩
  intro L _ φ hφ
  apply ModuleFlag.scale_injective (algebraMap L L⸨X⸩)
  exact eq φ hφ

variable {H : Hall} {X : Panel 2 H (PeriodFlags.Ix h d R)} {r : Pass D.1 H}

/-- The tilted Betti test is exactly the ordinary test at step k − R.
This form can be composed directly with the active jet calculation. -/
theorem CentralPlan.tilt_active
    (p : CentralPlan ok D ((tilt X R).pull r) (shiftedFlag T d R) s)
    (c : JetChart t D.1) (z : EmbeddingReturn D.1)
    (eq : p.evaluate (D.1.eval z.y) = (c.target (D.1.eval z.y)).shift (R : ℤ))
    (k : ℤ) (x : PeriodFlags.Ix h d R → ℂ) :
    x ∈ push (((tilt X R).pull r).P z.y).val (p.evaluate (D.1.eval z.y)) k ↔
      x ∈ push (X.P (r.lift z.y)).val (c.target (D.1.eval z.y)) (k - R) := by
  rw [eq, tilt_pull_push_shift, Panel.pull_P]

variable {D₀ : Subtype P} {N : Generators D₀} {B : Tests N}
    {v : LivePlan (admissible D₀ B.selection) D}

set_option maxHeartbeats 400000 in
/-- The unscaled inverse period and the original row array suffice
simultaneously for all marked points in this open and all Betti vectors. -/
theorem CentralPlan.tilt_rows
    (p : CentralPlan (admissible D₀ B.selection) D ((tilt X R).pull r) (shiftedFlag T d R) v)
    (c : JetChart t D.1) :
    ∃ a : D.1.A, a ≠ 0 ∧ ∀ z : EmbeddingReturn D.1, D.1.eval z.y a ≠ 0 →
      ∀ (k : ℤ) (x : PeriodFlags.Ix h d R → ℂ),
      x ∈ push (((tilt X R).pull r).P z.y).val (p.evaluate (D.1.eval z.y)) k ↔
        (∀ i : Fin R, k = (i.val : ℤ) + 1 →
          (rowsAt c.entry i).map (D.1.eval z.y) *ᵥ (((X.P (r.lift z.y))⁻¹).val *ᵥ x) = 0) ∧
        ((R : ℤ) < k → x = 0) := by
  obtain ⟨a, ha, eq⟩ := p.shifted_jet_open v.onChart c
  refine ⟨a, ha, fun z hz k x => ?_⟩
  exact (p.tilt_active c z (eq _ hz) k x).trans (c.mem_push _ _ k x)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
