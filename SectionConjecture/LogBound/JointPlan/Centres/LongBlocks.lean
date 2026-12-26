import SectionConjecture.LogBound.JointPlan.Centres.ActiveRegister
import SectionConjecture.LogBound.JointPlan.Centres.RetainedLift
import SectionConjecture.LogBound.JointPlan.Centres.ProbeProducts
import SectionConjecture.LogBound.JointPlan.Centres.BlockTransfer

/-!
# Moving and scalar parts of the ordinary long point

For trrank 45–98 and 293–360, retain both probes on their original columns
before the diagonal restriction. The equations of `RawBlocks.display`
identify the two filtrations at every level and the marker at each column.
The hypotheses need only hold on the good lifts.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.ProbeProducts

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open Nonstandard Grid ValuedLattice
open scoped Alphabet Schanuel.Circuit
open Filter Topology
open Active Active.Stage Realization MeasuredFlags ScalarCopy ScalarCopy.Labels
open FlagInterpolation (Tape Fits ReindexesFlags)
open Centres Centres.WireSide Centres.Restriction MarkedWires MarkedSystems FormalFlags

attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second

variable {Z : Systems} {V : Flags.Survey} {sch : V.Schedule} {h d : ℕ}

/-- Two ordinary probes on the unquotiented moving and scalar variables. -/
structure LongBlocks (Z : Systems) where
  F : Tape ℂ Z.moving.α
  G : Tape ℂ Z.moving.α
  w : Z.moving.α → ℝ
  F' : Tape ℂ (LongScalar Z)
  G' : Tape ℂ (LongScalar Z)
  v : LongScalar Z → ℝ

namespace LongBlocks

/-- The permutation used by the tensor identity is the one used to read the raw flags. -/
theorem longPerm_eq_listOrder (Z : Systems) : ActiveRegister.longPerm Z = listOrder Z := rfl

/-- The two probes are required to recover the display only on the retained lifts. -/
def Reads (B : LongBlocks Z) (D : Display Z.shape) : Prop :=
  ReindexesFlags (ActiveRegister.longPerm Z) (ModuleFlag.plus B.F B.F') D.active ∧
  ReindexesFlags (ActiveRegister.longPerm Z) (ModuleFlag.plus B.G B.G') D.dormant ∧
  D.marker ∘ ActiveRegister.longPerm Z = Sum.elim B.w B.v

section Raw

variable {W I X O : FI} {R : ℕ} {b : CentralBand} {M : Matrices W I X O h d R}
  {H : Ranks.Hodge h d R} (A : HodgeData (systems W h d R I X O).shape H)
  (energy : ℝ) (q : RawBlocks M)

/-- The two sets of coefficients retained with the matrices of a nomination. -/
def ofRaw (q : RawBlocks M) : LongBlocks (systems W h d R I X O) :=
  ⟨q.activeMoving, q.dormantMoving, twistMarker R energy M.moving,
    q.activeScalar, q.dormantScalar, longScalarMarker A energy⟩

/-- Recover the exact installed display, including the twist on the moving columns. -/
theorem reads_ofRaw (c : WireSide W h d R b) (w : ℕ) :
    (ofRaw A energy q).Reads (c.display A energy w M) := by
  obtain ⟨hF, hG, hm⟩ := q.display c A energy w
  unfold Reads
  rw [longPerm_eq_listOrder]
  refine ⟨?_, ?_, hm⟩
  · intro t x
    change x ∈ ModuleFlag.plus q.activeMoving q.activeScalar t ↔ _
    rw [← hF]
    rfl
  · intro t x
    change x ∈ ModuleFlag.plus q.dormantMoving q.dormantScalar t ↔ _
    rw [← hG]
    rfl

end Raw

private theorem fits_part {I L : Type} {P : ℕ} {F : Tape ℂ I} {H : Tape ℂ L}
    (h : Fits P H) (f : (I → ℂ) → (L → ℂ)) (hz : ∀ x, f x = 0 → x = 0)
    (hx : ∀ t x, x ∈ F t ↔ f x ∈ H t) : Fits P F where
  anti _ _ hab _ hy := (hx ..).mpr (h.anti hab ((hx ..).mp hy))
  lo := eq_top_iff.mpr fun x _ => (hx ..).mpr (by rw [h.lo]; trivial)
  hi := eq_bot_iff.mpr fun x hy => by
    have hm := (hx _ _).mp hy
    rw [h.hi] at hm
    exact hz x hm

/-- A range for a permuted sum gives the same range for both factors. -/
theorem fits_blocks {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {e : I ⊕ J ≃ L} {F : Tape ℂ I} {G : Tape ℂ J} {H : Tape ℂ L} {P : ℕ}
    (r : ReindexesFlags e (ModuleFlag.plus F G) H) (h : Fits P H) :
    Fits P F ∧ Fits P G := by
  have s : ReindexesFlags e.symm H (ModuleFlag.plus F G) := by
    intro t x
    simpa [Function.comp_assoc] using (r t (x ∘ e)).symm
  have hp := s.fits h
  constructor
  · refine fits_part hp (fun x => Sum.elim x 0) (fun x hx => funext fun i =>
      congrFun hx (.inl i)) ?_
    intro t x
    change x ∈ F t ↔ x ∈ F t ∧ (0 : J → ℂ) ∈ G t
    simp
  · refine fits_part hp (fun x => Sum.elim 0 x) (fun x hx => funext fun i =>
      congrFun hx (.inr i)) ?_
    intro t x
    change x ∈ G t ↔ (0 : I → ℂ) ∈ F t ∧ x ∈ G t
    simp

/-- The moving point before the translation by `-ScaleCap.l`. -/
def movingPoint (B : LongBlocks Z) {A : Arena} (W : LocalScale A) (P : ℕ) (k β : ℝ)
    (K : Region) : A (Band.regionWire K Z.moving).X :=
  (ProbeState.probe (K := Z.moving) W P k β B.F B.G B.w).restrict (K.all _)

/-- The scalar point contributed by the long list, with its own copy of the shared columns. -/
def scalarPoint (B : LongBlocks Z) {A : Arena} (W : LocalScale A) (P : ℕ) (k β : ℝ)
    (K : Region) : A (Band.regionWire K (ActiveRegister.longScalar Z)).X :=
  (ProbeState.probe (K := FI.of (LongScalar Z)) W P k β B.F' B.G' B.v).restrict (K.all _)

end LongBlocks

/-- Assemble the two probes in the order of the original long band. -/
def splitLong (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ) (i : ℕ)
    (B : LongBlocks Z) :
    (Q.engine i).arena (bandWireAt (sch := sch) a s (FI.of (ListIndex Z.shape)) i).X :=
  let K := (a.labels s sch.scale).region i
  ActiveRegister.stitchedLong Z K (B.movingPoint (W i) P (u i) (σ i) K)
    (B.scalarPoint (W i) P (u i) (σ i) K)

end

end SectionConjecture.LogBound.JointPlan.ProbeProducts
