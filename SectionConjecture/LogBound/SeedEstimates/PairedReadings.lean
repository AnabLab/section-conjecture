import SectionConjecture.LogBound.SeedEstimates.DisplayReadings
import SectionConjecture.LogBound.SeedEstimates.WindowBlocks

/-!
# Both readings at the retained lift

Use the two raw bases supplied by the marked windows. Their scalar
tapes can be chosen before proving the simultaneous frame estimates.
The resulting block retains the prescribed markers on both sides.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open Transport Function JointPlan.Centres JointPlan.Centres.WireSide
open JointPlan.Centres.Restriction MarkedWires
open scoped Alphabet

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)} {F : ModuleFlag K (PeriodFlags.Ix h d R)}
    {p : CentralPlan ok D Y F s} (a : DisplayColumns p) (b : a.u.Basis)
    {band : CentralBand} (forgotten : a.u.forgotten.α → ℝ)
    (poly other : ∀ w, ShortTranslations.Frame h (band.band w).len)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
    (wb wa : (a.cold.live.table π onto).Window a.cold.live.plan)
    {I X O : FI} {J : Ranks.Hodge h d R}
    {A : HodgeData (systems a.W h d R I X O).shape J}
    {main : Location A false} {arc : Location A true}
    {E : Extension main} {G : Extension arc}
    {Q Q' : BlockBases (systems a.W h d R I X O)}

namespace DisplayColumns

/-- Extract the two original moving tapes from either choice of scalar frames. -/
theorem lands_of_reading (src : wb.SourceGoal) (pb : EmbeddingReturn D.1)
    (source : ∀ M, Q.Presents M → wb.Source pb M) :
    wb.Lands pb Q.moving.tape Q.dormantMoving.tape :=
  (wb.source_iff_lands (src (a.cold.live.exhibits π onto)).2.1
    (Q.raw_matrices a.marker 0)).mp (source _ (Q.presents_matrices a.marker 0))

variable {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    (B : Scales.Band) (energy : ℝ) (v : ℕ → L →+* ℂ)
    (w u : ℕ → ℕ) (σ : ℕ → ℝ) (C : ℝ) (n i : ℕ)

local notation "commonSide" => a.side b forgotten poly
local notation "arcSide" => a.side b forgotten other

set_option maxHeartbeats 400000 in
/-- The common and arc readings may use distinct windows and translations.
Supply the estimates only for the two chosen raw bases. -/
theorem paired_block (src : wb.SourceGoal) (src' : wa.SourceGoal)
    (pb pa : EmbeddingReturn D.1) (cuts : b.MovingCuts a.marker forgotten)
    (place : A.jets.atPlace (LiftPairing.place v i))
    (ordinary : OrdinaryAt B (u i) R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding)
    (scales : main.inputScale = arc.inputScale)
    (left : Q.Readings commonSide E) (source : ∀ M, Q.Presents M → wb.Source pb M)
    (right : Q'.Readings arcSide G) (source' : ∀ M, Q'.Presents M → wa.Source pa M)
    (ranks : Bare.Window.KernelRanks commonSide wb wa pb pa)
    (conv : Conversion E (Real.exp (C * (u i : ℝ) ^ σ i)))
    (rb : Q.Ranges A a.marker energy band.radius) (ra : Q'.Ranges A a.marker energy band.radius)
    (eb : Q.Estimates commonSide false (w i) (u i) (σ i) C n)
    (ea : Q'.Estimates arcSide true (w i) (u i) (σ i) C n) :
    ∃ z : LiftPairing.BlockInput commonSide arcSide B energy v w u σ C n J I X O i,
      Bare.Window.AtBoth wb wa pb pa z ∧ z.μ = a.marker ∧ z.ν = a.marker := by
  have lb := a.lands_of_reading π onto wb src pb (Q := Q) source
  have la := a.lands_of_reading π onto wa src' pa (Q := Q') source'
  exact Bare.Window.paired_block (D := a.cold.live.table π onto) (d := a.cold.live.plan)
    (wb := wb) (wa := wa) (pb := pb) (pa := pa) (I := I) (X := X) (O := O)
    (A := A) (Q := Q) (Q' := Q') (F := E) (G := G)
    commonSide other B energy v w u σ C n i a.marker cuts place ordinary scales
    left right lb la ranks conv rb ra eb ea

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
