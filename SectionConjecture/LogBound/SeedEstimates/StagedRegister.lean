import SectionConjecture.LogBound.JointPlan.Centres.MarkedRegister
import SectionConjecture.LogBound.SeedEstimates.PreparedTilt

/-!
# One integral register for the live plan and its changes of reference

Trmark 45–62, 95–119. The marked plan fixes a family of columns.
A change of reference can change the basis and the markers, but its
rational columns still identify that same live root. Reserve the band
on the union of the original presentation and the other references.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open JointPlan.Centres PeriodFlags MarkedWires
open scoped Alphabet

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {h d R : ℕ} {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {p : CentralPlan ok D Y F s}

namespace PreparedTilt

/-- An extra reference uses the same stage, plan and shifted flag. -/
structure Reference (p : CentralPlan ok D Y F s) where
  panel : Panel 2 D.1 (PeriodFlags.Ix h d R)
  plan : CentralPlan ok D panel F s
  prepared : PreparedTilt plan

variable (a : PreparedTilt p) {ι : Type} [Finite ι] (refs : ι → Reference p)

/-- Adjoin the original columns even for an empty family of extra references. -/
abbrev withOriginal : Option ι → Reference p
  | none => ⟨Y, p, a⟩
  | some i => refs i

/-- Both comparisons are against the dimension of the actual live root. -/
def align (r : Reference p) : a.cols.W.α ≃ r.prepared.cols.W.α :=
  Fintype.equivOfCardEq (a.card_eq.trans r.prepared.card_eq.symm)

/-- Choose one register of the required shape and a reindexing for each
actual presentation before the cost or tolerance of a model is known.
Use `h' := 2 * f.π.a` by `TorusSelection.model_target_dim`. -/
theorem stage_register {h' : ℕ} (eq : h = h') (degree cap : Option ι → ℕ) :
    ∃ (base : FI)
      (e : ∀ i, (base.α ⊕ PeriodFlags.Ix h' d R) ≃
        (a.withOriginal refs i).prepared.cols.W.α)
      (P₀ : ℕ) (M L : ℝ),
      (∀ i j, |(a.withOriginal refs i).prepared.cols.marker j| ≤ M) ∧
      ∀ energy extra : ℝ,
        let band := displayBand R P₀ energy M (max L extra)
        band.twist = 200 * (R : ℝ) + energy - R ∧
        |200 * (R : ℝ) + energy| ≤ (band.radius : ℝ) ∧
        (OrientationData.margin band.radius : ℝ) ≤ band.reach ∧ extra ≤ band.reach ∧
        ∀ i, (OrientationData.margin (cap i) : ℝ) ≤ band.reach ∧
          FitsReference band R (degree i) energy
            (W := (a.withOriginal refs i).prepared.cols.W)
            (a.withOriginal refs i).prepared.cols.marker ∧
          FitsReference band R (degree i) energy (W := FI.of (base.α ⊕ PeriodFlags.Ix h' d R))
            ((a.withOriginal refs i).prepared.cols.marker ∘ e i) := by
  let g := fun i => a.align (a.withOriginal refs i)
  let μ := fun i => (a.withOriginal refs i).prepared.cols.marker ∘ g i
  obtain ⟨base, e, P₀, M, L, hμ, fits⟩ := a.cols.u.register_band eq μ degree cap
  have marks (i) (j) : |(a.withOriginal refs i).prepared.cols.marker j| ≤ M := by
    simpa only [μ, Function.comp_apply, Equiv.apply_symm_apply] using hμ i ((g i).symm j)
  refine ⟨base, fun i => e.trans (g i), P₀, M, L, marks, ?_⟩
  intro energy extra band
  obtain ⟨twist, shift, margin, more, test⟩ := fits energy extra
  refine ⟨twist, shift, margin, more, fun i => ⟨(test i).1, ?_, (test i).2⟩⟩
  refine ⟨(test i).2.degree_le, ?_⟩
  intro V G h d J A j
  exact (Restriction.Basis.listMarker_le A energy (marks i) j).trans
    (displayBand_radius R P₀ energy M (max L extra)).2

end PreparedTilt
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
