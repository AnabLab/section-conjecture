import SectionConjecture.LogBound.PathCoordinates.Twist
import SectionConjecture.LogBound.JointPlan.Centres.DisplayBand
import SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
import SectionConjecture.LogBound.SeedEstimates.WindowPathChange

/-!
# Polynomial frames and radius for the two factorial landings

The change between markings occurs in the nominated view. In either
marking's own coordinates the polynomial register has the identity frame.
Choose the degree and marker bounds before choosing the integral splitting.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

/-- The same frame for every self-comparison at this precision. -/
def ShortTranslations.neutralFrame (h l : ℕ) : ShortTranslations.Frame h l :=
  ⟨1, 0, 1, 0⟩

theorem PathCoordinates.Mark.frame_self {h l : ℕ} {A : Type} [AddCommGroup A]
    {Y : A} (m : PathCoordinates.Mark h (2 ^ l) Y) :
    m.frame m 1 0 = ShortTranslations.neutralFrame h l := by
  have hm : PathCoordinates.matrix m.basis m.basis = 1 :=
    Units.ext (PathCoordinates.linear_self m.basis)
  have hs : m.shift m = 0 := by
    apply m.basis.inj
    rw [map_zero]
    exact add_left_cancel ((m.shift_eq m).trans (add_zero m.root).symm)
  rw [PathCoordinates.Mark.frame, hm, hs]
  rfl

namespace MarkedWires.CentralBand

/-- Use this family on each side of the paired display. -/
def neutralPolynomial (b : CentralBand) (h w : ℕ) : ShortTranslations.Frame h (b.band w).len :=
  ShortTranslations.neutralFrame h (b.band w).len

theorem neutral_zero (b : CentralBand) (h : ℕ) (scale : ℕ → ℕ) :
    ∀ i, (b.neutralPolynomial h (scale i)).c = 0 := fun _ => rfl

end MarkedWires.CentralBand

namespace SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Function JointPlan.Centres MarkedWires
open JointPlan.Centres.Restriction

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)} {F : ModuleFlag K (PeriodFlags.Ix h d R)}
    {p : CentralPlan ok D Y F s} (a : DisplayColumns p)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
    (wb wa : (a.cold.live.table π onto).Window a.cold.live.plan)

set_option maxHeartbeats 400000 in
/-- Use the issued window twice if both samples are registered together.
The bound persists under every arc reindexing and the scalar coordinate
sets may be chosen later. -/
theorem DisplayColumns.factorial_band (cap : ℕ) :
    ∃ M : ℝ, (∀ j, |a.marker j| ≤ M) ∧ ∀ energy extra : ℝ,
      let P₀ := max (wb.degreeBound R) (wa.degreeBound R)
      let band := displayBand R P₀ energy M (max (OrientationData.margin cap : ℝ) extra)
      (OrientationData.margin cap : ℝ) ≤ band.reach ∧
      (OrientationData.margin band.radius : ℝ) ≤ band.reach ∧ extra ≤ band.reach ∧
      band.twist = 200 * (R : ℝ) + energy - R ∧
      |200 * (R : ℝ) + energy| ≤ (band.radius : ℝ) ∧
      wb.degreeBound R ≤ band.radius ∧ wa.degreeBound R ≤ band.radius ∧
      (∀ g, (wa.rebase g).degreeBound R ≤ band.radius) ∧
      ∀ (V G₀ : FI) {J : Ranks.Hodge h d R}
        (A : HodgeData (FactorialColumns.systems V G₀ a.W h d R).shape J) j,
        |Restriction.Basis.listMarker A energy a.marker j| ≤ band.radius := by
  obtain ⟨M, bound⟩ := Finite.exists_le (fun j => |a.marker j|)
  refine ⟨M, bound, ?_⟩
  intro energy extra P₀ band
  have reach : max (OrientationData.margin cap : ℝ) extra ≤ band.reach :=
    (le_abs_self _).trans (le_add_of_nonneg_left (Nat.cast_nonneg (OrientationData.margin band.radius)))
  have deg : P₀ ≤ band.radius := (displayBand_radius R P₀ energy M band.extra).1
  have marker : Restriction.Basis.markerBound R energy M ≤ (band.radius : ℝ) :=
    (displayBand_radius R P₀ energy M band.extra).2
  have arc : wa.degreeBound R ≤ band.radius := (le_max_right _ _).trans deg
  refine ⟨(le_max_left _ _).trans reach, le_add_of_nonneg_right (abs_nonneg band.extra),
    (le_max_right _ _).trans reach, rfl, ?_, (le_max_left _ _).trans deg, arc,
    fun g => (wa.rebase_degreeBound g R).le.trans arc, ?_⟩
  · exact (Restriction.Basis.fixedBound_input R energy).trans ((le_max_left _ _).trans marker)
  · intro V G₀ J A j
    exact (Restriction.Basis.listMarker_le A energy bound j).trans marker

end SeedEstimates.CircleSeed.GeometricTree.Ordinary
end SectionConjecture.LogBound
