import SectionConjecture.LogBound.JointPlan.Centres.RawBlocks
import SectionConjecture.LogBound.CatalogueLevels.SplitComparison
import SectionConjecture.LogBound.JointPlan.Centres.SplitTargets

/-!
# Both full products before excluding lifts

Trmark 7–31, trcal 114–161. The fixed diagram furnishes bases for
the unreduced moving and scalar summands on each lift of each centre.
Only the rank test needs the bounds used in the definition of success.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open MarkedWires Restriction MeasuredFlags ProbeProducts ActiveRegister
open Active Active.Stage Realization

attribute [local instance] Frame.finite Arena.Facts.holds StateSpace.CoreLaw.holds
  MarkedWires.Family.first MarkedWires.Family.second

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand}

/-- Two specializations of the fixed diagram. The changes from the
actual simultaneous bases are checked on all columns, before imposing
the duplicate equations or passing to the quotient. -/
structure FullLift (W I X O : FI) (h d R : ℕ) where
  z : LiftMatrices W I X O h d R
  common : WireSide.BlockBases (systems W h d R I X O)
  arc : WireSide.BlockBases (systems W h d R I X O)
  common_ok : common.Presents z.common
  arc_ok : arc.Presents z.arc

namespace FullLift

variable {S E K : Type} [CommRing S] [CommRing E] [Algebra S E]
    [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Nontrivial E]
    {P : LiftPairing (S := S) E K}
    (c a : WireSide W h d R b) (v : ℕ → K →+* ℂ)
    (energy : ℝ) (w u : ℕ → ℕ) (σ : ℕ → ℝ) (C : ℝ) (n : ℕ)
    (T : ∀ i, P.Γ i → FullLift W I X O h d R)
    (D : ∀ i, P.Γ i → Reference h d → ℝ)

local notation "Z" => systems W h d R I X O

/-- Use the actual display on every lift, independently of success. -/
abbrev frame : Frame (Z).shape h d :=
  P.pairedFrame c a v energy w u σ C n (fun i x => some (T i x).z) D

/-- Moving and scalar bases at the common centre. -/
def left (i : ℕ) (x : P.Γ i) : LongBlocks Z :=
  LongBlocks.ofRaw (T i x).z.data energy (WireSide.BlockBases.raw (T i x).common_ok)

/-- The paired bases at the arc centre. -/
def right (i : ℕ) (x : P.Γ i) : LongBlocks Z :=
  LongBlocks.ofRaw (T i x).z.data energy (WireSide.BlockBases.raw (T i x).arc_ok)

local notation "frm" => frame c a v energy w u σ C n T D

/-- Both blocks have the displayed flags and the actual markers. No
rank condition on x is used. -/
theorem reads (i : ℕ) (x : P.Γ i) :
    (left energy T i x).Reads ((frm).mainFlags i x) ∧
    (right energy T i x).Reads ((frm).arcFlags i x) := by
  have H := P.pairedFrame_at c a v energy w u σ C n (fun i t => some (T i t).z) D
    (i := i) (x := x) (z := (T i x).z) rfl
  unfold frame
  rw [H.1, H.2.1]
  exact ⟨LongBlocks.reads_ofRaw _ _ _ _ _, LongBlocks.reads_ofRaw _ _ _ _ _⟩

variable {V : Flags.Survey} {sch : V.Schedule} {Q : GridInputs.Input sch} {N : ℕ}
    {vr : Grid.Rates} (G : GridInputs.Layer Q N vr) (p : ℕ) (width ε : ℝ)

/-- The points are capped even when the corresponding lift failed the
rank test. The two tensor decompositions occur on the original wires. -/
theorem products (i : ℕ) (x : P.Γ i) :
    let l := targets (frm).common (((Z).shape.format width).levels ε) Q p G.sheet u σ i
      ((frm).mainFlags i x)
      (left energy T i x) (AddEquiv.refl _) (AddEquiv.refl _)
    let r := targets (frm).arc (((Z).shape.format width).levels ε) Q p G.sheet u σ i
      ((frm).arcFlags i x)
      (right energy T i x) (AddEquiv.refl _) (AddEquiv.refl _)
    l.product = (frm).splitCommon G p u σ width ε (left energy T) i x ∧
    r.product = (frm).splitArc G p u σ width ε (right energy T) i x ∧
    Arena.Caps ScaleCap.l ScaleCap.u l.product ∧
    Arena.Caps ScaleCap.l ScaleCap.u r.product := by
  intro l r
  exact ⟨rfl, rfl, l.productCap, r.productCap⟩

end FullLift
end SectionConjecture.LogBound.JointPlan.Centres
