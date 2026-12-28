import SectionConjecture.LogBound.JointPlan.Centres.ColdQuotient
import SectionConjecture.LogBound.PeriodFlags.RelativeFlag
import SectionConjecture.LogBound.SeedEstimates.ClearRead

/-!
# The cold target of the jet flag

For #2721 and trmark 7–31. The specialization leaves retain the original
ordered wires. Adjoin the target once, at the integral read. The resulting
restriction is the one used by IntegralCut.cold_allowed and cold_reads.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open JointPlan.Centres Transport RationalRead

variable {h d R : ℕ}

namespace RationalRead.Cleared

variable {W : Type} [Fintype W] {J : FI} {a : RationalRead W (PeriodFlags.Ix h d R)}
    {b : (J.α → ℤ) →ₗ[ℤ] (W → ℚ)} (c : a.Cleared b)

/-- The same restriction for the polynomial and duplicate outputs.
The extra cold coordinates are the two blocks of the target of (14.4). -/
def cold (c : a.Cleared b) : IntegralCut (FI.of (J.α ⊕ PeriodFlags.Ix h d R)) h d R (a.rows → ℤ) :=
  IntegralCut.withCold (W := J) c.equations c.columns

/-- Identify the rational relation with the actual integral restriction
and readout. The integer d of the clearing acts only on the live output. -/
theorem reads_cold (x : J.α → ℤ) (z : PeriodFlags.Ix h d R → ℤ) (y : PeriodFlags.Ix h d R → ℚ) :
    a.Reads (b x) y ↔
      ∃ v : c.cold.restriction.U, v.val = Sum.elim x z ∧
        includeZ _ (c.cold.restriction.read v) = c.d • y + includeZ _ z := by
  have eq : includeZ (PeriodFlags.Ix h d R) (c.cold.columns (Sum.elim x z)) =
      c.d • a.out.mulVecLin (b x) + includeZ _ z := by
    change includeZ (PeriodFlags.Ix h d R) (c.columns x + z) = _
    rw [map_add, c.out]
  have mem : Sum.elim x z ∈ c.cold.restriction.U ↔ b x ∈ a.space := c.allowed x
  rw [RationalRead.rational]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨⟨_, mem.mpr e⟩, rfl, eq⟩
  · rintro ⟨⟨v, hv⟩, hvx, ey⟩
    change v = _ at hvx
    subst v
    change includeZ (PeriodFlags.Ix h d R) (c.cold.columns (Sum.elim x z)) = _ at ey
    rw [eq] at ey
    exact ⟨mem.mp hv, smul_right_injective _ c.ne (add_right_cancel ey)⟩

end RationalRead.Cleared

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {X : Panel 2 D.1 (PeriodFlags.Ix h d R)}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {s : LivePlan ok D}

/-- One clearing in any full starting lattice, before any choice of threshold,
level or band. It keeps both outputs and every actual weight step. -/
theorem CentralPlan.cleared (p : CentralPlan ok D X F s) (J : FI)
    (b : (J.α → ℤ) →ₗ[ℤ] (s.root.n.α → ℚ)) (full : Submodule.span ℚ (Set.range b) = ⊤) :
    ∃ (c : p.read.Cleared b) (T : ModuleFlag ℚ (PeriodFlags.Ix h d R)),
      WeightAt (n := FI.of (PeriodFlags.Ix h d R)) (fun q : EmbeddingReturn D.1 => q.shot X) T ∧
      (∀ x z y, p.read.Reads (b x) y ↔
        ∃ v : c.cold.restriction.U, v.val = Sum.elim x z ∧
          includeZ _ (c.cold.restriction.read v) = c.d • y + includeZ _ z) ∧
      ∀ (j : ℝ → ℤ) t, ((T (j t)).restrictScalars ℤ).comap (includeZ (PeriodFlags.Ix h d R)) =
        ClearedLattice.rationalCut (includeZ (PeriodFlags.Ix h d R))
          (((((s.root.weight (j t)).restrictScalars ℤ).comap b).comap
            c.equations.ker.subtype).map (c.columns.comp c.equations.ker.subtype)) := by
  obtain ⟨T, ht, e⟩ := p.weights
  obtain ⟨c⟩ := p.read.exists_cleared b
  exact ⟨c, T, ht, c.reads_cold, c.strict full e⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
