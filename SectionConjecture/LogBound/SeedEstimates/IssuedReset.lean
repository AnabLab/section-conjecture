import SectionConjecture.LogBound.JointPlan.Centres.MovingRelabel
import SectionConjecture.LogBound.JointPlan.Centres.OriginalDisplay
import SectionConjecture.LogBound.JointPlan.Centres.TransferredTwist
import SectionConjecture.LogBound.SeedEstimates.CircleMoving
import SectionConjecture.LogBound.SeedEstimates.GeometricCoordinates
import SectionConjecture.LogBound.Active.Limits

/-!
# The issued probe in the prescribed moving marking

The ordinary reset is fixed before the grid. Keep the same vector of
weights in the probe and in the comparison at the measured page.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.JointPlan.ProbeProducts

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows Matrix
open Nonstandard Grid ValuedLattice Availability Transport Transport.Scale
open scoped Alphabet Schanuel.Circuit
open Active Active.Stage Realization MeasuredFlags ScalarCopy ScalarCopy.Labels
open FlagInterpolation (Fits)
open Centres Centres.WireSide Centres.Restriction MarkedWires MarkedSystems FormalFlags
open Wire Wire.Register DiskCentre
open SeedEstimates.CircleSeed.GeometricTree

attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second

variable {h d R : ℕ}

variable {V : Flags.Survey} {sch : V.Schedule} {n I X O : FI}
  {M₀ : ℕ → Matrices n I X O h d R}
local notation "Z₀" => systems n h d R I X O
local notation "J" => Ix.E (columns n)

/-- The selected long probe, before posting in any prepared alphabet.
The raw marker is part of this same ordinary choice at every retained index. -/
theorem issued_reset (Q : GridInputs.Input sch)
    (W : ∀ i, LocalScale (Q.engine i).arena) (σ : ℕ → ℝ)
    (s : ℕ) (b : CentralBand) (c : WireSide n h d R b)
    {H : ℕ → Ranks.Hodge h d R} (A : ∀ i, HodgeData (Z₀).shape (H i))
    (energy : ℝ) (raw : ∀ i, RawBlocks (M₀ i))
    (x : ℕ → Smooth n.α) (wt : n.α → ℤ) (retained : Set ℕ)
    (D : ℕ → Display (Z₀).shape) :
  let P := b.radius
  let a := c.family I X O
  let len := sch.scale
  let B := fun i => LongBlocks.ofRaw (A i) energy (raw i)
  let Pt : ∀ i, (Q.engine i).arena (Band.regionWire (b.band (len i)) n).X :=
    fun i => movingTarget a s Q P W (fun j => len j ^ 2) σ i (B i)
      (renameP (b.band (len i)) (x i).moveZ⁻¹)
  b.twist = 200 * (R : ℝ) + energy - R →
  (∀ i ∈ retained, FullLift.bounded P (B i) (D i)) →
  (∀ i ∈ retained, ∀ j, (M₀ i).moving j = (wt j : ℝ) / 2) →
  ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [Fintype J] (i : ★ℕ),
    test retained i → ∀ j₀ : n.α ≃ J, Coordinates n j₀ →
    let b₀ : ★CentralBand := ☆b
    let v := ☆(len i)
    let B₀ : Band := ☆(b₀.band v)
    let F₀ : iFlt ℂ J := ✧((raw i).activeMoving)
    let G₀ : iFlt ℂ J := ✧((raw i).dormantMoving)
    let ω : iVec ℝ J := ✧((B i).w)
    let reset := sailZ (i := J) ☆(x i)
    let k := Active.value (fun j => len j ^ 2) i
    let β := Active.Stage.sample σ i
    let sheet := Q.sheetAt W i
    ☆(Fits P F₀) ∧ ☆(Fits P G₀) ∧ (∀ j, |asVec ℝ J ω j| ≤ P) ∧
    (∀ l, st (asVec ℝ J ω l) = (wt (j₀.symm l) : ℝ) / 2 + st (☆(b.twist) : ★ℝ)) ∧
    ∃ r : Relabel (B₀.line J) (B₀.line J),
      r.Mirrors (B₀.pMap reset⁻¹.val) ∧
      ((☆(Pt i) : (SeedEstimates.CircleSeed.after (☆b) ☆(len i) (☆n)).Register (Q.arenaAt i)) =
        (r.play ((ProbeState.probeAt sheet P k β F₀ G₀ ω).band B₀)).shift
          (diskCap.lo - rig.lo)) := by
  intro P a len B Pt twist hD weight
  let u := fun j => len j ^ 2
  have sail := movingTarget_sail a s Q P W u σ B x
  have entry (l : n.α) : ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [Fintype J]
      (i : ★ℕ), test retained i → ∀ (j₀ : n.α ≃ J), Coordinates n j₀ →
        st (asVec ℝ J ✧((B i).w) (j₀ l)) = (wt l : ℝ) / 2 + st (☆(b.twist) : ★ℝ) := by
    let t : ℚ := wt l / 2
    eventually M =>
    intro _ _ _ i hi j₀ hj₀
    have eq : asVec ℝ J ✧((B i).w) (j₀ l) = (t : ★ℝ) + ☆(b.twist) := by
      rw [‡(Active.Stage.cast_rat t)]
      have h := hj₀.2 l
      unfold asVec
      unfold test at hi
      unfold columns at *
      transfer +merge [hi, h]
      have hh := eq_of_heq (Sigma.mk.inj h).2
      rw [hh]
      change twistMarker R energy (M₀ i).moving l = _
      simp [twistMarker, weight i hi l, t, twist]
    rw [eq, (Limited.ratCast t).st_add (‡(limited_fixed b.twist)), st_ratCast]
    simp [t]
  have all := Filter.eventually_all.mpr entry
  eventually M =>
  intro _ _ finJ i hi j₀ hj₀ b₀ l B₀ F₀ G₀ ω reset k β sheet
  have bd : test {i | FullLift.bounded P (B i) (D i)} i := by
    unfold test at *
    transfer +merge [hi]
    exact hD i hi
  unfold test at hi bd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold F₀
    transfer +merge [bd]
    exact (LongBlocks.fits_blocks bd.1.1 bd.2.1).1
  · unfold G₀
    transfer +merge [bd]
    exact (LongBlocks.fits_blocks bd.1.2.1 bd.2.2.1).1
  · intro j
    unfold asVec ω
    rw [‡(Active.Stage.cast_nat P)]
    transfer +merge [bd]
    rename_i j
    rw [← show (D i).marker (ActiveRegister.longPerm Z₀ (.inl j)) = (B i).w j from
      congrFun bd.1.2.2 (.inl j)]
    exact bd.2.2.2 _
  · intro j
    obtain ⟨l, rfl⟩ := j₀.surjective j
    rw [j₀.symm_apply_apply]
    exact ‡all l i hi j₀ hj₀
  · obtain ⟨r, hr, eq⟩ := ‡sail i
    unfold reset
    unfold sailZ at *
    rw [‡(asGL_inv ℤ_[2]), ‡(asGL_val ℤ_[2]), Band.pMap_asMat] at hr ⊢
    unfold Relabel.Mirrors Band.mapP at hr ⊢
    unfold Pt
    unfold Relabel.play movingTarget LongBlocks.movingPoint ProbeState.probeAt at eq ⊢
    unfold B₀ b₀ l k β sheet F₀ G₀ ω
    unfold Labels.band at hr eq
    unfold GridInputs.Input.sheetAt Active.value Active.Stage.sample diskCap rig at eq ⊢
    transfer +merge [hr, eq]
    exact ⟨_, hr, eq⟩

end SectionConjecture.LogBound.JointPlan.ProbeProducts
