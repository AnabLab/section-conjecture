import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import SectionConjecture.LogBound.SeedEstimates.AdmissibleModel
import SectionConjecture.LogBound.SeedEstimates.CentralPlan
import SectionConjecture.LogBound.SeedEstimates.ScalarAction

/-!
# Read ordinary generation in the selected category

For #2721, trperiod 1129–1157. The generators are pulled along their
actual passes. All panel matrices are read in the initial desk's field.
The output retains the ordered actions on the specialized live factors.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period FlagRealization PeriodFlags

variable [Tangent.Current] {K : IntermediateField ℚ ℂ}

section

variable {P : Desk K → Prop} [IsDirectedOrder (Subtype P)] {ok : Inputs P}

/-- The category reads a panel directly, before refining to witness its arrows. -/
def Model.view (M : Model ok) (d : Subtype P) : PanelView M.C d.1.val where
  obj X := M.obj ⟨d, X⟩
  unit := M.unit d
  sum := M.sum d
  tensor := M.tensor d
  arrow u := (M.maps _ _ _).mpr (Object.map_of_panel (D := d) u)

end

omit [Tangent.Current] in
theorem desk_trdeg (D : Desk K) : Algebra.trdeg ℚ K < Cardinal.aleph0 := by
  let := D.val.toAlgebra
  have : FaithfulSMul D.A K := (faithfulSMul_iff_algebraMap_injective D.A K).mpr D.inj
  have : Algebra.FiniteType ℚ D.A :=
    Algebra.FiniteType.trans (S := D.E) inferInstance inferInstance
  rw [← trdeg_add_eq ℚ D.A, trdeg_eq_zero_iff.mpr D.algebraic, add_zero]
  exact trdeg_lt_aleph0_of_finiteType

variable [HodgeMetric.Rules] {D₀ : Desk K} {d : Subtype (principal D₀)}
    {N : Generators d} (B : Tests N) {X : SystemData} {f : Pass d.1 X.X.H} (x : N X f)
    (hK : letI := D₀.val.toAlgebra; IsFractionRing D₀.A K)

include x hK in
/-- Both scalar action and playability for the system with its prescribed pass. -/
theorem Tests.detected (u : Starts X) (mono : u.Mono) :
    ((admissible.model d B.selection).view d).Detected (X.X.V.pull f) := by
  obtain ⟨Z, obj, conn, _, scalar⟩ :=
    B.scalar_action x (admissible.model d B.selection) hK u mono
  exact ⟨(B X f x).good.sound.pull f, Z, obj, conn, scalar⟩

include x hK in
omit [HodgeMetric.Rules] in
/-- Apply generation at the generic point once. On all sufficiently late
desks we then have the whole central calculation and the ordered live plan.
The closure input is the statement of #3972. -/
theorem Tests.jet_plan {h a R : ℕ} {I : Type} [DecidableEq I] [Fintype I]
    {Y : Panel 2 d.1 I} {Z : Fin h → Panel 2 d.1 (Fin 2)}
    (T : FlagData K h)
    (close : DetectorClosure ((admissible.model d B.selection).view d))
    (curve : ((admissible.model d B.selection).view d).Detected Y)
    (units : ∀ j, ((admissible.model d B.selection).view d).Detected (Z j))
    (U : Panel 2 d.1 (PeriodFlags.Ix h a R))
    (built : Built Y Z U) (matrix : U.matrix d.1.val = conn T a R) :
    Spreads (admissible d B.selection) ⟨d, U⟩ (flag T a R) := by
  let M := admissible.model d B.selection
  have rich := B.rich x 0 M hK
  have gen := ordinary_generation T (M.view d) rich (desk_trdeg D₀) close curve units U built matrix
  exact M.spreads (admissible.stable d B.selection) gen

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
