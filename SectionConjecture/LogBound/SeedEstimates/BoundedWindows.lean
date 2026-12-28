import SectionConjecture.LogBound.SeedEstimates.PairedReadings
import SectionConjecture.LogBound.SeedEstimates.CanonicalDegrees
import SectionConjecture.LogBound.JointPlan.Centres.PairedEstimates

/-!
# The paired block from two bounded windows

The only flags used here are the prescribed four readings on each
window. Bound the degrees before the lift, then use compactness on the
two moving parts. The full scalar equivalence is used even away from
the copied diagonal.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide.BlockBases

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires Restriction MeasuredFlags
open scoped Alphabet

theorem Degrees.ranges_of_le {W I X O : FI} {h d R P N : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData (systems W h d R I X O).shape H} {μ : W.α → ℝ} {energy : ℝ}
    {Q : BlockBases (systems W h d R I X O)} (q : Q.Degrees P) (hp : P ≤ N)
    (hm : ∀ j, |Basis.listMarker A energy μ j| ≤ N) :
    Q.Ranges A μ energy N := by
  refine ⟨hm, ?_, ?_⟩
  · exact ((blockMatrix_range _ _ _ P).mpr ⟨q.moving, q.scalar⟩).mono hp
  · exact ((blockMatrix_range _ _ _ P).mpr ⟨q.dormantMoving, q.dormantScalar⟩).mono hp

end SectionConjecture.LogBound.JointPlan.Centres.WireSide.BlockBases

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open Transport Function JointPlan.Centres JointPlan.Centres.WireSide
open JointPlan.Centres.Restriction MarkedWires
open Equations.Jet MeasuredFlags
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

variable {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    (B : Scales.Band) (energy : ℝ) (v : ℕ → L →+* ℂ)
    (w u : ℕ → ℕ) (σ : ℕ → ℝ) (C : ℝ) (i : ℕ)

local notation "commonSide" => a.side b forgotten poly
local notation "arcSide" => a.side b forgotten other

set_option maxHeartbeats 400000 in
/-- A common conversion estimate, polynomial output logarithms, and
fixed bounds on the moving frames suffice for both full lists. -/
theorem bounded_block (src : wb.SourceGoal) (src' : wa.SourceGoal)
    (pb pa : EmbeddingReturn D.1) (cuts : b.MovingCuts a.marker forgotten)
    (place : A.jets.atPlace (LiftPairing.place v i))
    (ordinary : OrdinaryAt B (u i) R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding)
    (scales : main.inputScale = arc.inputScale)
    (left : Q.Readings commonSide E) (source : ∀ M, Q.Presents M → wb.Source pb M)
    (right : Q'.Readings arcSide G) (source' : ∀ M, Q'.Presents M → wa.Source pa M)
    (ranks : Bare.Window.KernelRanks commonSide wb wa pb pa)
    (j : Fin R)
    (full : ∀ k D' i' t x m o, scalarVector (W := a.W) D' i' t x m o ∈ Q.scalar.tape k ↔
      polynomialShear E j (Param.mk 0 D' i' t x m o) ∈ dormantBox E k)
    (full' : ∀ k D' i' t x m o, scalarVector (W := a.W) D' i' t x m o ∈ Q'.scalar.tape k ↔
      polynomialShear G j (Param.mk 0 D' i' t x m o) ∈ dormantBox G k)
    (db : wb.degreeBound R ≤ band.radius) (da : wa.degreeBound R ≤ band.radius)
    (hm : ∀ l, |Basis.listMarker A energy a.marker l| ≤ band.radius)
    {r l : ℕ} {fee T τ : ℝ} (hk : 2 ≤ u i) (hadm : B.admits τ (σ i))
    (hN : Fintype.card (ListIndex (systems a.W h d R I X O).shape) ≤ u i ^ r)
    (conv : Conversion E fee) (hfee : fee ≤ Real.exp (C * (u i : ℝ) ^ σ i))
    (hy : ∀ m, ‖E.output m‖ ≤ (u i : ℝ) ^ l) (hT : 1 ≤ T)
    (bound : ∀ M : BlockBases (systems a.W h d R I X O),
      wb.Lands pb M.moving.tape M.dormantMoving.tape →
        (commonSide).MovingSimultaneous M.moving T ∧
        (commonSide).MovingSimultaneous M.dormantMoving T)
    (bound' : ∀ M : BlockBases (systems a.W h d R I X O),
      wa.Lands pa M.moving.tape M.dormantMoving.tape →
        (arcSide).MovingSimultaneous M.moving T ∧
        (arcSide).MovingSimultaneous M.dormantMoving T) :
    let n := (commonSide).matchedPower r l T
    let cost := pairConstant d R r n C
    ∃ z : LiftPairing.BlockInput commonSide arcSide B energy v w u σ cost n J I X O i,
      Bare.Window.AtBoth wb wa pb pa z ∧ z.μ = a.marker ∧ z.ν = a.marker := by
  intro n cost
  have rb : Q.Ranges A a.marker energy band.radius :=
    (wb.polynomial_degrees left source full).ranges_of_le db hm
  have ra : Q'.Ranges A a.marker energy band.radius :=
    (wa.polynomial_degrees right source' full').ranges_of_le da hm
  obtain ⟨hb, hd⟩ := bound Q (a.lands_of_reading π onto wb src pb (Q := Q) source)
  obtain ⟨ha, he⟩ := bound' Q' (a.lands_of_reading π onto wa src' pa (Q := Q') source')
  obtain ⟨pay, eb, ea⟩ := left.paired_estimates (Q' := Q') arcSide j (w i) full rb cuts
    hk hadm hN ordinary conv hfee hy hT hb hd ha he
  exact a.paired_block b forgotten poly other π onto wb wa B energy v w u σ cost n i
    src src' pb pa cuts place ordinary scales left source right source' ranks pay rb ra eb ea

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
