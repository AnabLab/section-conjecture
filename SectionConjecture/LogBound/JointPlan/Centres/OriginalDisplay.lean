import SectionConjecture.LogBound.JointPlan.Centres.DiskIdentify
import SectionConjecture.LogBound.JointPlan.Centres.OriginalProducts

/-!
# The central case of the very same moving probe

Trrank 45–98. Only on a good lift do we need estimates to measure
the moving block. The two filtrations and the twist marker here are
those of the original columns in the full tensor product.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FullLift

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open Nonstandard Grid ValuedLattice Availability PadCalculus
open scoped Alphabet
open Active Active.Stage Realization MeasuredFlags MarkedWires ProbeProducts
open FlagInterpolation (Fits)
open MarkedSystems FormalFlags ScalarCopy ScalarCopy.Labels Jet.PowerFrame ProbeState Restriction

attribute [local instance] Frame.finite Arena.Facts.holds StateSpace.CoreLaw.holds
  MarkedWires.Family.first MarkedWires.Family.second

variable {Z : Systems}

/-- The hypotheses used on the full moving and scalar list. -/
def bounded (P : ℕ) (B : LongBlocks Z) (D : Display Z.shape) : Prop :=
  B.Reads D ∧ Fits P D.active ∧ Fits P D.dormant ∧ ∀ x, |D.marker x| ≤ P

private def ranges [M : World] [Arith M] [BandRules M] (P : ℕ) (I : Type) [FrameIx I]
    (F G : iFlt ℂ I) (w : iVec ℝ I) : Prop :=
  ☆(Fits P F) ∧ ☆(Fits P G) ∧ (∀ j, |asVec ℝ I w j| ≤ P)

/-- Project from the full flags, then measure the actual moving block
on the supplied sheet. No change of its active or dormant basis or
of its marker is required. -/
theorem central (P : ℕ) (D : ℕ → Display Z.shape) (B : ℕ → LongBlocks Z) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [Fintype (columns Z.moving).E] (i : ★ ℕ),
      test {n | bounded P (B n) (D n)} i →
      let I := (columns Z.moving).E
      let F : iFlt ℂ I := ✧((B i).F)
      let G : iFlt ℂ I := ✧((B i).G)
      let w : iVec ℝ I := ✧((B i).w)
      ∀ {k β : ★ ℝ} {a : ★ Arena} {c : ℕ} (m : GridSystem k a c)
        (h : m.Generic β) (W : Sheet a) (J : Band),
      (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt W j) (m.node j)) →
      ∃ X : Case I, DiskCentre.CentralDisplay k X F G w ∧ X.Costs k P ∧
        m.toRegisterModel.Rep ((probeAt W P k β F G w).band J) ((measure m h).run J X) := by
  eventually M =>
  intro _ _ _ i hB I F G w k β a c m h W J sound
  unfold test at hB
  suffices ranges P I F G w by
    obtain ⟨X, ha, hd, hm, hc, hp⟩ :=
      ‡(exists_block P) I m h W F G w J sound this.1 this.2.1 this.2.2
    exact ⟨X, ⟨ha, hd, hm⟩, hc, hp⟩
  unfold ranges F G w
  refine ⟨?_, ?_, ?_⟩
  · transfer +merge [hB]
    exact (LongBlocks.fits_blocks hB.1.1 hB.2.1).1
  · transfer +merge [hB]
    exact (LongBlocks.fits_blocks hB.1.2.1 hB.2.2.1).1
  · intro j
    unfold asVec
    rw [‡(Stage.cast_nat P)]
    transfer +merge [hB]
    rename_i j
    rw [← show (D i).marker (ActiveRegister.longPerm Z (.inl j)) = (B i).w j from
      congrFun hB.1.2.2 (.inl j)]
    exact hB.2.2.2 _

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand}
variable {S E K : Type} [CommRing S] [CommRing E] [Algebra S E]
    [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Nontrivial E]
    {P : LiftPairing (S := S) E K}
    (c a : WireSide W h d R b) (v : ℕ → K →+* ℂ)
    (energy : ℝ) (w u : ℕ → ℕ) (σ : ℕ → ℝ) (C : ℝ) (n : ℕ)
    (T : ∀ i, P.Γ i → FullLift W I X O h d R)
    (D : ∀ i, P.Γ i → Reference h d → ℝ)

local notation "frm" => frame c a v energy w u σ C n T D

/-- Both sides of the same good lift meet the hypotheses of `central`. -/
theorem good (i : ℕ) (x : P.Γ i) (hx : x ∈ (frm).good i)
    (hk : 2 ≤ u i) (hs : 1 / 2 ≤ σ i) :
    bounded b.radius (left energy T i x) ((frm).mainFlags i x) ∧
    bounded b.radius (right energy T i x) ((frm).arcFlags i x) := by
  have hr := reads c a v energy w u σ C n T D i x
  obtain ⟨z, he, _, hz⟩ :=
    (P.mem_pairedFrame_good c a v energy w u σ C n (fun j t => some (T j t).z) D i x).mp hx
  obtain ⟨h₁, h₂, _⟩ :=
    P.pairedFrame_at c a v energy w u σ C n (fun j t => some (T j t).z) D he
  obtain ⟨hm, hf, hg, _⟩ := (c.estimated z.data energy (w i) z.common hz.common).bounds hk hs
  obtain ⟨hm', hf', hg', _⟩ := (a.estimated z.data energy (w i) z.arc hz.arc).bounds hk hs
  refine ⟨⟨hr.1, ?_⟩, ⟨hr.2, ?_⟩⟩
  · unfold frame
    rw [h₁]
    exact ⟨hf, hg, hm⟩
  · unfold frame
    rw [h₂]
    exact ⟨hf', hg', hm'⟩

end SectionConjecture.LogBound.JointPlan.Centres.FullLift
