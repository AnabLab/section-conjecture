import SectionConjecture.LogBound.PeriodFlags.GenericFrame
import SectionConjecture.LogBound.SeedEstimates.PrincipalDesks
import SectionConjecture.LogBound.SeedCategory.PlanColumns

/-!
# The prescribed jet on the same principal refinements as the diagram

For #2721, trperiod 1129–1157. Descend the entries of the adapted frame,
its inverse and all row identities at once. Encode this ordinary flag as
a constant Laurent flag so that comparison with the central diagram can
use the same finite column tests as the Laurent vertices.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open SeedCategory.Pivot PeriodFlags Filter
open scoped PowerSeries LaurentSeries

variable {K : IntermediateField ℚ ℂ} {h d R : ℕ} {T : FlagData K h}

/-- All the coordinates for the prescribed jets on one refinement. -/
structure JetChart (t : FrameData T d R) (D : Desk K) where
  entry : Entry h d R → D.A
  value : ∀ i, D.val (entry i) = t.val i

namespace JetChart

variable {t : FrameData T d R} {D₀ D : Desk K}

/-- Any sufficiently late refinement carrying the diagram also carries
the chosen jet frame. No evaluated point occurs in the choice. -/
theorem eventually (hK : letI := D₀.val.toAlgebra; IsFractionRing D₀.A K)
    (t : FrameData T d R) :
    ∀ᶠ D : Subtype (principal D₀) in atTop, Nonempty (JetChart t D.val) := by
  filter_upwards [eventually_all.mpr fun i =>
    principal.eventually_value hK (t.val i)] with D eq
  choose a ha using eq
  exact ⟨a, ha⟩

variable (c : JetChart t D)

/-- The flag in de Rham coordinates of the prescribed system. -/
def target {L : Type} [Field L] (φ : D.A →+* L) : ModuleFlag L (PeriodFlags.Ix h d R) :=
  framed ((frameAt c.entry).map φ) t.e

theorem generic : c.target D.val = flag T d R := by
  have e : (frameAt c.entry).map D.val = t.M.val := by
    apply Matrix.ext
    intro i j
    simp [frameAt, c.value, FrameData.val]
  rw [target, e, t.adapted]

/-- The same covariant rows describe each nontrivial step after any
specialization, including points with algebraic relations. -/
theorem step {L : Type} [Field L] (φ : D.A →+* L) (i : Fin R) :
    c.target φ ((i : ℤ) + 1 - R) = LinearMap.ker ((rowsAt c.entry i).map φ).mulVecLin :=
  (t.spec (RingHom.id K) D.val D.inj c.entry c.value φ i).symm

/-- A constant family in the Laurent variable, over all field points. -/
def family : FlagFamily D.A (PeriodFlags.Ix h d R) :=
  fun L _ φ => (c.target φ).vecScale (algebraMap L L⸨X⸩)

theorem columns : FiniteSteps c.family ∧ ∀ j, HasColumns c.family j := by
  let A := (frameAt c.entry).map (PowerSeries.C : D.A →+* D.A⟦X⟧)
  have e : c.family = fun (L : Type) [Field L] (φ : D.A →+* L) =>
      framed (spec φ A) t.e := by
    funext L _ φ
    rw [family, target, ModuleFlag.scale_frame]
    congr 1
    apply Matrix.ext
    intro i j
    simp only [A, spec, Matrix.map_apply, PowerSeries.map_C, PowerSeries.coe_C]
    rfl
  rw [e]
  exact ⟨FiniteSteps.of_frame A t.e, HasColumns.of_frame A t.e⟩

end JetChart
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
