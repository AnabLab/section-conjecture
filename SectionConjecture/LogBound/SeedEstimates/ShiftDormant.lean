import SectionConjecture.LogBound.SeedEstimates.SpinCentre
import SectionConjecture.LogBound.SeedEstimates.CentreGradings
import SectionConjecture.LogBound.SeedEstimates.FrameMove

/-!
# The displaced dormant flag in the actual nominated table

Read the Hodge flag at the grading of the displaced centre. The same
numbering and integral basis as for the active disk put this flag on the
raw moving columns, before restriction or passage to a quotient.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid PadCalculus
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (Fits push)
open JointPlan.Centres JointPlan.Centres.WireSide
open Active.Stage (test)
open ScalarCopy.Labels (columns)

variable {P : Type} {m : FI}

local instance {I : Type} [DecidableEq I] [Fintype I] : Nonempty (MHS I) :=
  ⟨MHS.step _ 0⟩

/-- Read the displaced grading in the stage by moving its ordinary Hodge
flag from the numbered columns. The bound concerns only this one mark. -/
theorem GradingAt.move_flag (B : P → PointComparison m) (N : ℕ) :
    ∀ᵂ M, ∀ [IndexWorld M] [Fintype (columns m).E]
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      (j : m.α ≃ (columns m).E) (e : m.α ≃ I), Coordinates m j → Coordinates m e →
      ∀ {y : ★P} {H : GL I (★ℂ)}, GradingAt B y H → ☆(Fits N (B ⬡y).M.F) →
      quiescent H = push (basisMap (★ℂ) (j.symm.trans e))
        (asFlt ℂ (columns m).E ✧((B ⬡y).M.F)) := by
  eventually M =>
  intro _ _ I _ _ _ j e hj he y H grade fit
  obtain ⟨b, hb, rfl⟩ := grade
  have h := ‡casts_mhs I ✧((⬡b).M) N (by
    transfer +merge [hb, fit, ‡(SeedEstimates.natCast_star N)]
    cases hb
    subst_vars
    exact fit)
  refine Eq.trans (congrArg quiescent ?_) (h.2.trans ?_)
  · congr 1
    unfold PointComparison.H
    transfer +merge
    rfl
  · apply ‡(Coordinates.move_flag m) j e hj he
    unfold columns
    transfer +merge [hb]
    cases hb
    rfl

variable {R ι : Type} [CommRing R] [Tangent.Current] [Finite ι] {Z : Bare R P ι}
    {d : Plan Z.φ Z.root.n Z.root.shot Z.root.flag} (v : Z.Window d)

local notation "J" => Ix.E (columns Z.root.n)

/-- The grading used at the central landing gives the exact dormant tape
of any nomination on these matrices after the fixed Betti change. -/
theorem Bare.Window.nominated_dormant (hs : v.Specializes)
    (ρ : ℕ → P) (retained : Set ℕ)
    {I X O : FI} {h t r₀ : ℕ} {π : ℕ → Matrices Z.root.n I X O h t r₀}
    (source : ∀ i ∈ retained, v.Source (ρ i) (π i)) (q : ∀ i, RawBlocks (π i))
    (r : GL Z.root.n.α ℤ) (eq : r.val.map (Int.castRingHom ℂ) = v.b.val) :
    letI : Nonempty P := ⟨ρ 0⟩
    ∀ᵂ M, ∀ [IndexWorld M] [Fintype J] [DecidableEq J]
      {I₀ : Type} [Fintype I₀] [DecidableEq I₀] [FrameIx I₀]
      (i : ★ℕ), test retained i →
      ∀ (j : Z.root.n.α ≃ J) (e : Z.root.n.α ≃ I₀), Coordinates Z.root.n j →
      Coordinates Z.root.n e → ∀ {y : ★P} {G : GL I₀ (★ℂ)}, y = ☆(ρ i) →
      GradingAt Z.root.shot y G →
      let f := toTable (m := Z.root.n) r (j.symm.trans e).symm
      push ((f.map zReal).map cxMap) (quiescent G) = asFlt ℂ J ✧((q i).dormantMoving) := by
  let : Nonempty P := ⟨ρ 0⟩
  have ho i (hi : i ∈ retained) := v.ordinary hs (source i hi) (q i)
  have hd i (hi : i ∈ retained) :
      (q i).dormantMoving = push v.b.val (Z.root.shot (ρ i)).M.F := by
    rw [(ho i hi).2.2.2.1, PointComparison.H, quiescent_mu]
  eventually M =>
  intro _ _ _ I₀ _ _ _ i hi j e hj he y G hy grade f
  subst y
  unfold test at hi
  have move := ‡(GradingAt.move_flag Z.root.shot v.N) j e hj he grade (by
    transfer +merge [hi]
    exact v.hodge _ (ho _ hi).1)
  refine (‡(toTable_push (m := Z.root.n) r v.b.val eq) (j.symm.trans e) _ _ move).trans ?_
  congr 1
  unfold columns
  transfer +merge [hi]
  exact (hd _ hi).symm

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
