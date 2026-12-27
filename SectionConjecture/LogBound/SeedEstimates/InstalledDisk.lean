import SectionConjecture.LogBound.SeedEstimates.OrderedPage
import SectionConjecture.LogBound.SeedEstimates.WindowGrade
import SectionConjecture.LogBound.JointPlan.Centres.MarkedStage

/-!
# Descending the direct disk on the ordered page

Apply the stage conclusion of M5 to the ordinary sample before the
pattern is restored. The seats, including repeated occurrences and
the two types of anchor, retain their order. One disk and one centre
estimate work for all markings at an ordinary index.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows LimitStates
open CircleSeed MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard HodgeState ArchSlice Transport.PeriodCalibration Active Active.Stage
open scoped Grid Alphabet

universe u

section Page

variable {B : Type} {R : B → ℕ → Type} {ι : B → Type}
    {Λ : Type u} (r : SourceRecipe Λ)
    {sh : Λ → BlockShape} {data : Λ → PairedData}
    (pages : ∀ l, BlockPage ι R (sh l) (data l))
    (b : CentralBand) {w : ℕ} (D : FI)
    (φ : Pattern (r.stdWire (b.preimage w) data).X (Band.regionWire (b.preimage w) D).X)

local notation "root" => r.page (b.preimage w) pages

/-- The pattern on the unshifted inputs uses exactly the order of
the recipe. No plan, tariff or calibrated walk is needed here. -/
theorem emitted_installed [Arena.Facts] {a : Arena} (s : BlockStates ι R a) :
    (SamplePages.moving b w D (root).blocks (φ.pre (root).order)).sample
      GridInputs.cap.width s = installed r pages b D φ s := by
  rw [SamplePages.moving_sample, Pattern.eval_pre, installed]
  have hw : diskTherm.width = GridInputs.cap.width := sub_zero _
  rw [r.stdSrc_eq (t := diskTherm) rfl _ pages s _]
  · rw [hw]
  · rw [hw]
    clear emitted_installed φ
    induction r <;> simp_all [SourceRecipe.All]

end Page

variable [Tangent.Current] {B : Type} {n : B → Type}
    [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R : ℕ → B → ℕ → Type} {Λ : Type u} (r : SourceRecipe Λ)
    {sh : Λ → BlockShape} {data : ℕ → Λ → PairedData}
    (pages : ∀ i l, BlockPage (fun b => n b × n b) (R i) (sh l) (data i l))
    (b : CentralBand) (w : ℕ → ℕ) (D : FI)
    {A : ℕ → Arena} (W : ∀ i, ℤ → ComplexState (A i) GridInputs.cap Unit)
    {N : ℕ → Type} (g : ∀ i, N i → ∀ b (K : Region), R i b K.len → Displaced.Grade (n b))

/-- Recover the recentered block on the given grade before the shared
pattern is applied. This is the state read by the moving program. -/
def directNotes (i : ℕ) (ν : N i) (z : ℂ) (α : ℝ) :
    BlockStates (fun b => n b × n b) (R i) (A i) :=
  fun b K q => recenter ((g i ν b K q).mark z α) (W i) K

/-- The ordinary comparison on the whole ordered source with a pattern
chosen before the marking, but allowed to depend on the index. -/
def direct (i : ℕ)
    (φ : Pattern (r.stdWire (b.preimage (w i)) (data i)).X (Band.regionWire (b.preimage (w i)) D).X)
    (ν : N i) (z : ℂ) (α : ℝ) : A i (Band.regionWire (b.band (w i)) D).X :=
  let root := r.page (b.preimage (w i)) (pages i)
  (SamplePages.moving b (w i) D root.blocks (φ.pre root.order)).sample
    GridInputs.cap.width (directNotes W g i ν z α)

/-- At the chosen index, with the same pattern and every marking,
the direct sample agrees with the installed expression. -/
theorem direct_installed (i : ℕ)
    (φ : Pattern (r.stdWire (b.preimage (w i)) (data i)).X (Band.regionWire (b.preimage (w i)) D).X)
    (ν : N i) :
    direct r pages b w D W g i φ ν = fun z α =>
      installed r (pages i) b D φ (directNotes W g i ν z α) := by
  let := Arena.Facts.holds
  funext z α
  exact emitted_installed r (pages i) b D φ _

end SectionConjecture.LogBound.SeedEstimates.M5
