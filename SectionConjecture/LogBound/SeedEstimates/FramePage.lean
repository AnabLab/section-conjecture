import SectionConjecture.LogBound.SeedEstimates.PaidPage
import SectionConjecture.LogBound.SeedEstimates.OrderedPage

/-!
# Change of frame in the original sample

Trmark 187–220 and trcal 114–189. Relabel each seed, retaining
the block order, the pattern, the seat plan and the full page.
The same change is used on repeated occurrences of a grade.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence PeriodBounds
open Grid HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates Arena
open Schanuel Circuit BundleLabels Seating Transport Transport.PeriodCalibration
open HodgeState ArchSlice.Wire.Letters Matrix
open scoped Alphabet

namespace FrameReset

variable {B : Type} {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} (d : ∀ b (K : Region), R b K.len → GL (ι b) ℤ_[2])
    {X : Type} [AddCommGroup X]

def change : Feed ι R X → Feed ι R X
  | .anchor h => .anchor h
  | .seed b K q e => .seed b K q ((renameP K (d b K q)).trans e)

def move : Feed ι R X → X ≃+ X
  | .anchor _ => .refl _
  | .seed b K q e => e.symm.trans ((renameP K (d b K q)).trans e)

theorem change_emit [PeriodBounds.Alphabet X] (f : Feed ι R X) {A : Arena} (T : ℝ)
    (s : BlockStates ι R A) :
    (change d f).emit T s = run (move d f).toEquiv (f.emit T s) := by
  cases f with
  | anchor h => exact (run_id _).symm
  | seed b K q e =>
    simp only [change, move, Feed.emit]
    rw [← run_seq]
    congr 1
    exact Equiv.ext fun v => by simp

variable {Y : Type} [AddCommGroup Y] (m : SampleProduct ι R Y)

abbrev sample : SampleProduct ι R Y where
  src := { m.src with feed := fun j => change d (m.src.feed j) }
  pat := m.pat

/-- Same bin plan and width estimates. Only the pointwise reset changes. -/
theorem ready [Finite B] {N : ℕ} {k : ℝ} (p : Plan R N) (h : Ready k m p) :
    Ready k (sample d m) p := by
  refine ⟨h.one, ⟨⟨h.fits.card, h.fits.width, ?_⟩, h.fits.rank⟩, h.plan, ?_⟩
  · intro j
    change (change d (m.src.feed j)).Fits N k
    have ok := h.fits.fits j
    generalize m.src.feed j = f at *
    cases f <;> exact ok
  · obtain ⟨e, he⟩ := h.reset
    let g (j : m.src.J) := move d (m.src.feed j)
    let e₀ : m.src.Z ≃+ m.src.Z := AddEquiv.piCongrRight g
    refine ⟨e.trans e₀, ?_⟩
    intro A T s
    change packPi (fun j : m.src.J => (change d (m.src.feed j)).emit T s) = _
    simp_rw [change_emit]
    rw [packPi_run]
    change run _ (m.src.emit T s) = _
    rw [he, ← run_seq]
    rfl

variable {k : ℝ} {a : ThermalData k} {t : Therm} (W : GridW a t)

/-- Exact cancellation before any projection, hence on the original
pattern too. No regularity is required away from the matched angles. -/
theorem sample_eq (x : Flags ι R) :
    (sample d m).sample t.width (states W (fun b K q => placed (d b K q) (x b K q))) =
      m.sample t.width (states W x) := by
  apply congrArg m.pat.eval
  apply congrArg (fun z : ∀ j : m.src.J, a.c.fuel.A (m.src.X j) => packPi z)
  funext j
  change (change d (m.src.feed j)).emit _ _ = (m.src.feed j).emit _ _
  cases m.src.feed j with
  | anchor => rfl
  | seed b K q e =>
    have eq := placed_emit (d b K q) (x b K q) W K (AddEquiv.refl _)
    rw [show (AddEquiv.refl _).toEquiv = Equiv.refl _ from rfl, run_id] at eq
    simp only [change, Feed.emit, states]
    have same := congrArg (run e.toEquiv) eq
    rw [← run_seq] at same
    exact same

open Real

/-- Install the corrected readings in the disk certified for the
direct page. The frame change is independent of the two angles and
all copies of a grade see it. The pattern and the centre are retained. -/
theorem disk [Arena.Facts] [Finite B] {S C ε : ℝ} {N : ℕ} {p : Plan R N}
    (ok : Ready k m p) (he : 0 < ε)
    (direct : ℂ → ℝ → Flags ι R) (paid : Spin → Flags ι R) (arg : Spin → ℝ)
    (hinj : Function.Injective (fun θ => (swirl S θ, arg θ)))
    {sector : Set ℝ} (y : ℂ → a.c.fuel.A Y)
    (spec : SpecAt t.width k S C (ε/32)
      (fun z α => m.sample t.width (states W (direct z α))) y sector)
    (bound : √(Nat.card m.src.J : ℝ) * (4 * exp (-k/4)) ≤ ε/32 * √(log k))
    (cost : ∀ θ b K q, dist (recenter (direct (swirl S θ) (arg θ) b K q) W K)
      (recenter (paid θ b K q) W K) ≤ 4 * exp (-k/4)) :
    Ready k (sample d m) p ∧ ∃ notes : ℂ → ℝ → Flags ι R,
      (∀ θ b K q, notes (swirl S θ) (arg θ) b K q = placed (d b K q) (paid θ b K q)) ∧
      SpecAt t.width k S C (ε/16)
        (fun z α => (sample d m).sample t.width (states W (notes z α))) y sector := by
  refine ⟨ready d m p ok,
    RootedSweep.on_issued he (sample d m) d direct paid arg hinj y ?_ bound cost⟩
  simp_rw [sample_eq]
  exact spec

end FrameReset

end SectionConjecture.LogBound.SeedEstimates.M5
