import SectionConjecture.LogBound.SeedEstimates.MarkedLanding
import SectionConjecture.LogBound.JointPlan.Centres.DisplayBand

/-!
# Paired window readings on a common integral splitting

The two short polynomial frames can differ. Their integral kernel, its
basis and the cut are fixed before the lifts are chosen. Compare ranks
on the original moving tapes, independently of all scalar bases.
-/

set_option autoImplicit false
set_option Elab.async false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid ValuedLattice
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows Matrix
open MarkedSystems FormalFlags FlagInterpolation MarkedWires
open JointPlan.Centres JointPlan.Centres.Restriction JointPlan.Centres.WireSide
open MeasuredFlags
open scoped Alphabet

namespace JointPlan.Centres.WireSide

variable {W I X O : FI} {h d R : ℕ} {band : CentralBand}
    (c : WireSide W h d R band) (poly : ∀ w, ShortTranslations.Frame h (band.band w).len)

/-- Change only the short translations at the arc. -/
def withPolynomial : WireSide W h d R band := { c with polynomial := poly }

/-- Dimension of the step on the forgotten columns before choosing a block basis. -/
def kernelRank (U : Tape ℂ W.α) (r : ℤ) : ℕ :=
  let ι : (c.source.forgotten.α → ℂ) →ₗ[ℂ] (Source c.source.forgotten h d R → ℂ) :=
    { toFun := fun z => Sum.elim z (Sum.elim 0 0)
      map_add' := by intro x y; ext (j | j | j) <;> simp
      map_smul' := by intro a x; ext (j | j | j) <;> simp }
  Module.finrank ℂ (((U r).comap (c.basis.moving.map (Int.cast : ℤ → ℂ)).mulVecLin).comap ι)

theorem kernelRank_frame (U : BlockFrame W.α) (r : ℤ) :
    c.kernelRank U.tape r = Module.finrank ℂ (c.forgottenTape U r) := rfl

/-- The basis estimates still needed after the ordinary readings. -/
structure BlockBases.Estimates (Q : BlockBases (systems W h d R I X O))
    (arc : Bool) (w k : ℕ) (s C : ℝ) (n : ℕ) : Prop where
  active : Simultaneous (c.presentation I X O w) arc Q.first.tape (Real.exp (C * (k : ℝ) ^ s))
  dormant : Simultaneous (c.presentation I X O w) arc Q.second.tape ((k : ℝ) ^ n)

end JointPlan.Centres.WireSide

namespace SeedEstimates.CircleSeed.GeometricTree.Bare.Window

variable {T P ι : Type} [CommRing T] [Tangent.Current] [Finite ι]
    {D : Bare T P ι} {d : Plan D.φ D.root.n D.root.shot D.root.flag}
    {wb wa : D.Window d} {pb pa : P} {I X O : FI} {h t R : ℕ}
    {band : CentralBand} (c : WireSide D.root.n h t R band)
    (f : ∀ w, ShortTranslations.Frame h (band.band w).len)

/-- The two rank checks at the given Betti marks. -/
structure KernelRanks (wb wa : D.Window d) (pb pa : P) : Prop where
  active : ∀ r, c.kernelRank (push (wb.b.val * (D.root.shot pb).P.val) (D.atZero pb)) r =
    c.kernelRank (push (wa.b.val * (D.root.shot pa).P.val) (D.atZero pa)) r
  dormant : ∀ r, c.kernelRank (push wb.b.val (quiescent (D.root.shot pb).H)) r =
    c.kernelRank (push wa.b.val (quiescent (D.root.shot pa).H)) r

/-- In the prepared coordinates these ranks do not involve the choice of window. -/
theorem KernelRanks.of_identity (hb : wb.b = 1) (ha : wa.b = 1)
    (active : ∀ r, c.kernelRank (push (D.root.shot pb).P.val (D.atZero pb)) r =
      c.kernelRank (push (D.root.shot pa).P.val (D.atZero pa)) r)
    (dormant : ∀ r, c.kernelRank (quiescent (D.root.shot pb).H) r =
      c.kernelRank (quiescent (D.root.shot pa).H) r) :
    KernelRanks c wb wa pb pa := by
  constructor
  · simpa only [hb, ha, Units.val_one, one_mul] using active
  · simpa only [hb, ha, Units.val_one, FlagInterpolation.push_one] using dormant

set_option maxHeartbeats 400000 in
/-- Preserve both actual marks and both marker equalities for the dependent
test of `PhysicalLayer.centres_of_cuts`. Only the common side needs conversion. -/
theorem paired_block {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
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
    (ea : Q'.Estimates (c.withPolynomial f) true (w i) (u i) (σ i) C n) :
    ∃ s : LiftPairing.BlockInput c (c.withPolynomial f) B energy v w u σ C n H I X O i,
      AtBoth wb wa pb pa s ∧ s.μ = μ ∧ s.ν = μ := by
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
  exact ⟨s, ⟨lb, la⟩, rfl, rfl⟩

end SeedEstimates.CircleSeed.GeometricTree.Bare.Window
end SectionConjecture.LogBound
