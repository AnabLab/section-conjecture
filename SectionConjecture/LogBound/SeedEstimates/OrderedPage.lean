import SectionConjecture.LogBound.SeedEstimates.AssignedSeats
import SectionConjecture.LogBound.SeedEstimates.PageProgram
import SectionConjecture.LogBound.JointPlan.Centres.DiskIdentify

/-!
# Reading the ordered page in the measured bins

Main 6227–6231, trmark 164–220 and trcal 97–189. Choose a plan for the list of occurrences.
The actual bin at each seed emits the chosen marked note. The two anchors
use the interval after translation to zero. The width, sample and output
band are those of the original measurement.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows
open CircleSeed MarkedWires Grid Groups JointPlan.DiskCentre
open HodgeState ArchSlice Transport.PeriodCalibration
open scoped Grid Alphabet

universe u

variable {B : Type} [Fintype B] {R : B → ℕ → Type} {N : ℕ} {ι : B → Type}

section Bin

variable [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {k : ℝ} {a : ThermalData k} {t : Therm} {r : Region} {C : Type} [Finite C]

/-- At every seed use exactly the copied grade. The relabelling of
its block takes place after the common temperature translation. -/
def SameNote (p : Plan R N) (j : Fin N) (W : GridW a t)
    (marks : Marks ι R) (θ : Spin) : SamplePages.Block ι R C r → Prop
  | .anchor _ => True
  | .seed b g e =>
    p.bin (b, j) = ⟨r, g⟩ ∧
    selected p marks (b, j) θ = marks θ b r g ∧
    (SamplePages.Block.seed b g e).feed.emit t.width (songs W marks θ) =
      run e.toEquiv (recenter (selected p marks (b, j) θ) W r)

omit [Fintype B] in
theorem Copied.sameNote {p : Plan R N} {j : Fin N} {v : SamplePages.Block ι R C r}
    (h : Copied p j v) (W : GridW a t) (marks : Marks ι R) (θ : Spin) :
    SameNote p j W marks θ v := by
  cases v with
  | anchor => trivial
  | seed b g e =>
    have eq : selected p marks (b, j) θ = marks θ b r g :=
      congrArg (fun f : Seating.Bin R b => marks θ b f.r f.g) h
    refine ⟨h, eq, ?_⟩
    rw [eq]
    rfl

end Bin

variable [∀ b, Finite (ι b)] {L₀ : Type u} (r : SourceRecipe L₀)
    {sh : L₀ → BlockShape} {data : L₀ → PairedData}
    (pages : ∀ l, BlockPage ι R (sh l) (data l))

/-- The threshold depends only on the list of column types and the
length coefficient. The reset fixes the individual bins even when
the output pattern forgets a coordinate. -/
theorem reserve (sh : L₀ → BlockShape) (L : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {K : (r.shape sh).J → Region} {k : ℝ}, 1 ≤ k →
      (∀ j, ((K j).len : ℝ) ≤ L * Real.log k) →
      ∀ {B : Type} [Fintype B] {I : B → Type} [∀ x, Finite (I x)]
        {R : B → ℕ → Type}, (∀ x, Nonempty (R x 0)) →
      ∀ v : ∀ j, SamplePages.Block I R ((r.shape sh).W j) (K j),
        ∃ (p : Plan R n) (idx : (r.shape sh).J ↪ Fin n), p.Fits k ∧
          (∀ j, Copied p (idx j) (v j)) ∧
          ∃ e : (p.src I).Z ≃+ (SamplePages.sources v).Z, AssignedReset v p idx e ∧
            ∀ {Y : Type} [AddCommGroup Y] (φ : Pattern (SamplePages.sources v).Z Y),
              Ready k (SamplePages.sample v φ) p := by
  obtain ⟨n, hn⟩ := SamplePages.format (r.shape sh).W L
  filter_upwards [eventually_ge_atTop n] with m hm
  intro K k hk len B _ I _ R hR v
  exact seat_blocks v hR hk ((hn hk len v).mono hk hm)

variable {J ε : ℝ} {w : ℕ} (b : CentralBand) (D : FI) (q : Plan R N)
    (budget : Budget ι N GridInputs.cap.width J (wireAmplitude ι N J GridInputs.cap) ε)
    (φ : Pattern (r.stdWire (b.preimage w) data).X (Band.regionWire (b.preimage w) D).X)
    (probe : Probe (Band.regionWire (b.band w) D).X) (t : ℝ)
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (wires : Family ι q ℓ σ)

local notation "root" => r.page (b.preimage w) pages
local notation "m" => Moving.ofPage budget b w D (root) q φ probe t wires

/-- The ordered root on the disk cap, including the final change of band. -/
def installed {a : Arena} (s : BlockStates ι R a) : a (Band.regionWire (b.band w) D).X :=
  run (SamplePages.restore b w D).toEquiv
    (φ.eval (r.stdSrc a diskTherm (b.preimage w) data
      (fun l => (pages l).value GridInputs.cap.width s)))

private theorem all_refl {L : Type u} {X : L → Type*} (x : ∀ l, X l) (p : SourceRecipe L) :
    p.All fun l => x l = x l := by
  induction p <;> simp_all [SourceRecipe.All]

/-- One equality for every song, with the actual anchors of the measured
page. The grid itself is still at the original temperature. -/
theorem sample_eq [Arena.Facts] {a : Arena} (s : BlockStates ι R a) :
    (m).m.sample GridInputs.cap.width s = installed r pages b D φ s := by
  have hw : diskTherm.width = GridInputs.cap.width := sub_zero _
  apply SourceRecipe.moving_value budget b w D q probe t wires r pages φ s rfl hw
  rw [hw]
  exact all_refl (fun l => (pages l).value GridInputs.cap.width s) r

/-- Apply a geometric specification at the given angle family, sector and
centre directly to the sample of the moving program. -/
theorem spec [Arena.Facts] {a : Arena} {S C δ : ℝ} {sector : Set ℝ}
    (state : ℂ → ℝ → BlockStates ι R a) (y : ℂ → a (Band.regionWire (b.band w) D).X)
    (h : SpecAt GridInputs.cap.width (w ^ 2 : ℕ) S C δ
      (fun s u => installed r pages b D φ (state s u)) y sector) :
    SpecAt GridInputs.cap.width (w ^ 2 : ℕ) S C δ
      (fun s u => (m).m.sample GridInputs.cap.width (state s u)) y sector := by
  simp_rw [sample_eq]
  exact h

end SectionConjecture.LogBound.SeedEstimates.M5
