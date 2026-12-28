import SectionConjecture.LogBound.SeedEstimates.BoundedWindows
import SectionConjecture.LogBound.SeedEstimates.TranslatedReadings
import SectionConjecture.LogBound.SeedEstimates.TestedLift
import SectionConjecture.LogBound.JointPlan.Centres.OutputLogBounds
import SectionConjecture.LogBound.JointPlan.Centres.ScalarCuts
import SectionConjecture.LogBound.JointPlan.Centres.AlignedScalar

/-!
# Quantitative paired reading for the factorial torus

Both windows use the original point slots. The common extension uses
the prescribed endpoint logarithms. Take the last jet once on each
side and transfer all shorter jets by the cut identity for the ramp.
The two powers 1 and 2 pay for the fixed list and the output logarithms.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.LiftPairing

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires Restriction WireSide
open FactorialColumns (torusAt)
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand}
    {c a : WireSide W h d R b} {B : Scales.Band} {energy C : ℝ}
    {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {v : ℕ → K →+* ℂ} {w u : ℕ → ℕ} {σ : ℕ → ℝ} {n i : ℕ}
    {H : Ranks.Hodge h d R}

/-- The active identities hold on the full independent scalar lists.
Keep the two torus presentations at the same order and the bound for
the prescribed common logarithms. -/
def BlockInput.ScalarTapes (s : BlockInput c a B energy v w u σ C n H I X O i) : Prop :=
  ∃ j : Fin R, j.val + 1 = R ∧
    push (splitScalarFrame s.F).mat (centredScalarTape s.F j) = s.Q.scalar.tape ∧
    push (splitScalarFrame s.G).mat (centredScalarTape s.G j) = s.Q'.scalar.tape ∧
    (∀ l, ‖s.F.output l‖ ≤ (u i : ℝ) ^ 2) ∧
    ∃ (y y' : s.data.outputVariables.α → ℂˣ) (z : Fin h → ℂ)
      (L' : s.data.outputVariables.α → ℂ) (ramp fac : s.data.outputVariables.α),
      s.F = torusAt s.main tatePeriodUnit y (s.data.chosenOutputLog y z) ramp fac ∧
      s.G = torusAt s.arc tatePeriodUnit y' L' ramp fac

/-- The four scalar inputs to the physical comparison for the two
raw records of this particular nomination. -/
theorem BlockInput.Matches.scalar_tapes
    {s : BlockInput c a B energy v w u σ C n H I X O i}
    {z : LiftMatrices W I X O h d R} {t : z.Nomination c a B energy (w i) (u i)}
    (match₀ : s.Matches z t) (full : s.ScalarTapes) :
    ∃ j : Fin R, j.val + 1 = R ∧
      push (splitScalarFrame s.F).mat (centredScalarTape s.F j) = t.common.activeScalar ∧
      (splitScalarFrame s.F).tape = t.common.dormantScalar ∧
      push (splitScalarFrame s.G).mat (centredScalarTape s.G j) = t.arc.activeScalar ∧
      (splitScalarFrame s.G).tape = t.arc.dormantScalar := by
  obtain ⟨j, hj, first, second, _⟩ := full
  rw [match₀.common, match₀.other]
  exact ⟨j, hj, first, s.left.splitScalar_tape, second, s.right.splitScalar_tape⟩

end SectionConjecture.LogBound.JointPlan.Centres.LiftPairing

namespace SectionConjecture.LogBound

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid ValuedLattice
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows Matrix
open MarkedSystems FormalFlags FlagInterpolation MarkedWires
open JointPlan.Centres JointPlan.Centres.Restriction JointPlan.Centres.WireSide
open MeasuredFlags
open scoped Alphabet

namespace SeedEstimates.CircleSeed.GeometricTree.Bare.Window

variable {T P ι : Type} [CommRing T] [Tangent.Current] [Finite ι]
    {D : Bare T P ι} {d : Plan D.φ D.root.n D.root.shot D.root.flag}
    {wb wa : D.Window d} {pb pa : P} {I X O : FI} {h t R : ℕ}
    {band : CentralBand} (c : WireSide D.root.n h t R band)
    (f : ∀ w, ShortTranslations.Frame h (band.band w).len)

set_option maxHeartbeats 400000 in
/-- Preserve both actual marks and both marker equalities for the dependent
test of `PhysicalLayer.centres_of_cuts`. Only the common side needs conversion. -/
private theorem paired_scalar_block {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (B : Scales.Band) (energy : ℝ) (v : ℕ → K →+* ℂ)
    (w u : ℕ → ℕ) (σ : ℕ → ℝ) (C : ℝ) (n i : ℕ)
    {H : Ranks.Hodge h t R} {A : HodgeData (systems D.root.n h t R I X O).shape H}
    {main : Location A false} {arc : Location A true}
    {F : Extension main} {G : Extension arc} {Q Q' : BlockBases (systems D.root.n h t R I X O)}
    (μ : D.root.n.α → ℝ) (cuts : c.basis.MovingCuts μ c.forgotten)
    (place : A.jets.atPlace (LiftPairing.place v i))
    (ordinary : OrdinaryAt B (u i) R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding)
    (scales : main.inputScale = arc.inputScale)
    (left : Q.Readings c F) (right : Q'.Readings (c.withPolynomial f) G)
    (lb : wb.Lands pb Q.moving.tape Q.dormantMoving.tape)
    (la : wa.Lands pa Q'.moving.tape Q'.dormantMoving.tape)
    (ranks : KernelRanks c wb wa pb pa)
    (conv : Conversion F (Real.exp (C * (u i : ℝ) ^ σ i)))
    (rb : Q.Ranges A μ energy band.radius) (ra : Q'.Ranges A μ energy band.radius)
    (eb : Q.Estimates c false (w i) (u i) (σ i) C n)
    (ea : Q'.Estimates (c.withPolynomial f) true (w i) (u i) (σ i) C n)
    (j : Fin R) (hj : j.val + 1 = R)
    (first : push (splitScalarFrame F).mat (centredScalarTape F j) = Q.scalar.tape)
    (second : push (splitScalarFrame G).mat (centredScalarTape G j) = Q'.scalar.tape)
    (out : ∀ l, ‖F.output l‖ ≤ (u i : ℝ) ^ 2)
    (y y' : A.outputVariables.α → ℂˣ) (z : Fin h → ℂ) (L' : A.outputVariables.α → ℂ)
    (ramp fac : A.outputVariables.α)
    (mainEq : F = FactorialColumns.torusAt main tatePeriodUnit y (A.chosenOutputLog y z) ramp fac)
    (arcEq : G = FactorialColumns.torusAt arc tatePeriodUnit y' L' ramp fac)
    (test : LiftPairing.PairTest h t R) (holds : test A main arc F G) :
    ∃ s : LiftPairing.BlockInput c (c.withPolynomial f) B energy v w u σ C n H I X O i,
      AtBoth wb wa pb pa s ∧ s.μ = μ ∧ s.ν = μ ∧ s.ScalarTapes ∧
        test s.data s.main s.arc s.F s.G := by
  have ha (r : ℤ) : Module.finrank ℂ (c.forgottenTape Q.moving r) =
      Module.finrank ℂ ((c.withPolynomial f).forgottenTape Q'.moving r) := by
    change c.kernelRank Q.moving.tape r = c.kernelRank Q'.moving.tape r
    rw [lb.active, la.active]
    exact ranks.active r
  have hd (r : ℤ) : Module.finrank ℂ (c.forgottenTape Q.dormantMoving r) =
      Module.finrank ℂ ((c.withPolynomial f).forgottenTape Q'.dormantMoving r) := by
    change c.kernelRank Q.dormantMoving.tape r = c.kernelRank Q'.dormantMoving.tape r
    rw [lb.dormant, la.dormant]
    exact ranks.dormant r
  let s : LiftPairing.BlockInput c (c.withPolynomial f) B energy v w u σ C n H I X O i :=
    { data := A, atPlace := place, ordinary := ordinary
      main := main, arc := arc, scales := scales
      F := F, G := G, Q := Q, Q' := Q', left := left, right := right
      μ := μ, ν := μ, D := Real.exp (C * (u i : ℝ) ^ σ i), D' := 0
      conversion := conv
      first := rb.frames (c := c) cuts le_rfl eb.active eb.dormant
      second := ra.frames (c := (c.withPolynomial f)) cuts (Real.exp_pos _).le ea.active ea.dormant
      reindex := Equiv.refl _, weights := fun _ => rfl, active := ha, dormant := hd }
  refine ⟨s, ⟨lb, la⟩, rfl, rfl, ?_, holds⟩
  unfold LiftPairing.BlockInput.ScalarTapes
  exact ⟨j, hj, first, second, out, y, y', z, L', ramp, fac, mainEq, arcEq⟩

end SeedEstimates.CircleSeed.GeometricTree.Bare.Window
end SectionConjecture.LogBound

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

namespace DisplayColumns

open FactorialColumns (torusAt rampAt cut_rampAt)

variable {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    (B : Scales.Band) (energy : ℝ) (v : ℕ → L →+* ℂ)
    (w u : ℕ → ℕ) (σ : ℕ → ℝ) (C : ℝ) (i : ℕ)

local notation "commonSide" => a.side b forgotten poly
local notation "arcSide" => a.side b forgotten other

set_option maxHeartbeats 400000 in
/-- After choosing the windows the only basis estimates needed are the
two uniform moving bounds. The cost is independent of the chosen return. -/
theorem torus_block (src : wb.SourceGoal) (src' : wa.SourceGoal)
    (hb : wb.b = 1) (z₀ : Fin h → ℤ) (ha : wa.b = b.pathGL (PeriodFlags.translateGL d z₀))
    (pb pa : EmbeddingReturn D.1) (hpb : pb ∈ wb.W) (hpa : pa ∈ wa.W)
    (cuts : b.MovingCuts a.marker forgotten)
    (place : A.jets.atPlace (LiftPairing.place v i))
    (ordinary : OrdinaryAt B (u i) R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding)
    (scales : main.inputScale = arc.inputScale)
    (ranks : Bare.Window.KernelRanks commonSide wb wa pb pa)
    (db : wb.degreeBound R ≤ band.radius) (da : wa.degreeBound R ≤ band.radius)
    (hm : ∀ l, |Basis.listMarker A energy a.marker l| ≤ band.radius)
    {T τ : ℝ} (hk : 2 ≤ u i) (hadm : B.admits τ (σ i))
    (hN : Fintype.card (ListIndex (systems a.W h d R I X O).shape) ≤ u i ^ 1)
    (y y' : A.outputVariables.α → ℂˣ) (z : Fin h → ℂ) (L' : A.outputVariables.α → ℂ)
    (ramp fac : A.outputVariables.α)
    (read : p.ReadsAt pb (torusAt main tatePeriodUnit y (A.chosenOutputLog y z) ramp fac))
    (read' : p.TranslatedAt (PeriodFlags.translateGL d z₀) pa (torusAt arc tatePeriodUnit y' L' ramp fac))
    (paid : let E := torusAt main tatePeriodUnit y (A.chosenOutputLog y z) ramp fac
      (∀ j, ‖E.output j‖ ≤ (u i : ℝ) ^ 2) ∧
      ∃ fee : ℝ, Conversion E fee ∧ fee ≤ Real.exp (C * (u i : ℝ) ^ σ i))
    (hT : 1 ≤ T)
    (bound : ∀ M : BlockBases (systems a.W h d R I X O),
      wb.Lands pb M.moving.tape M.dormantMoving.tape →
        (commonSide).MovingSimultaneous M.moving T ∧
        (commonSide).MovingSimultaneous M.dormantMoving T)
    (bound' : ∀ M : BlockBases (systems a.W h d R I X O),
      wa.Lands pa M.moving.tape M.dormantMoving.tape →
        (arcSide).MovingSimultaneous M.moving T ∧
        (arcSide).MovingSimultaneous M.dormantMoving T)
    (test : LiftPairing.PairTest h d R)
    (holds : test A main arc (torusAt main tatePeriodUnit y (A.chosenOutputLog y z) ramp fac)
      (torusAt arc tatePeriodUnit y' L' ramp fac)) :
    let n := (commonSide).matchedPower 1 2 T
    let cost := pairConstant d R 1 n C
    ∃ q : LiftPairing.BlockInput commonSide arcSide B energy v w u σ cost n J I X O i,
      Bare.Window.AtBoth wb wa pb pa q ∧ q.μ = a.marker ∧ q.ν = a.marker ∧ q.ScalarTapes ∧
        test q.data q.main q.arc q.F q.G := by
  intro n cost
  have hR := A.order_pos
  let j : Fin R := ⟨R - 1, by omega⟩
  have hj : j.val + 1 = R := by dsimp [j]; omega
  obtain ⟨Q, left, source, full⟩ := a.polynomial_readings b forgotten poly π onto wb src hb
    pb hpb main y (A.chosenOutputLog y z) (fun l => rampAt y ramp fac R (l.val + 1))
    (fun _ _ h => cut_rampAt (Nat.succ_le_succ h) y ramp fac R) j hj read
  obtain ⟨Q', right, source', full'⟩ := a.translated_polynomial_readings b forgotten other π onto wa src'
    (PeriodFlags.translateGL d z₀) ha
    pa hpa arc y' L' (fun l => rampAt y' ramp fac R (l.val + 1))
    (fun _ _ h => cut_rampAt (Nat.succ_le_succ h) y' ramp fac R) j hj read'
  obtain ⟨out, fee, conv, pay⟩ := paid
  have rb : Q.Ranges A a.marker energy band.radius :=
    (wb.polynomial_degrees left source full).ranges_of_le db hm
  have ra : Q'.Ranges A a.marker energy band.radius :=
    (wa.polynomial_degrees right source' full').ranges_of_le da hm
  have lb := a.lands_of_reading π onto wb src pb (Q := Q) source
  have la := a.lands_of_reading π onto wa src' pa (Q := Q') source'
  obtain ⟨mb, db'⟩ := bound Q lb
  obtain ⟨ma, da'⟩ := bound' Q' la
  obtain ⟨paid', eb, ea⟩ := left.paired_estimates (Q' := Q') arcSide j (w i) full rb cuts
    hk hadm hN ordinary conv pay out hT mb db' ma da'
  exact Bare.Window.paired_scalar_block (D := a.cold.live.table π onto) (d := a.cold.live.plan)
    (wb := wb) (wa := wa) (pb := pb) (pa := pa) (I := I) (X := X) (O := O)
    (A := A) (Q := Q) (Q' := Q')
    (F := torusAt main tatePeriodUnit y (A.chosenOutputLog y z) ramp fac)
    (G := torusAt arc tatePeriodUnit y' L' ramp fac)
    commonSide other B energy v w u σ cost n i a.marker cuts place ordinary scales
    left right lb la ranks paid' rb ra eb ea j hj
    (left.centredScalar_tape j full) (right.centredScalar_tape j full') out
    y y' z L' ramp fac rfl rfl test holds

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
