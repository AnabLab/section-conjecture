import SectionConjecture.LogBound.SeedEstimates.CentralInput
import SectionConjecture.LogBound.SeedEstimates.ResetMirror

/-!
# Central flags on the measured page

Trmark 298–318 and 372–378. Fix one change for each marked lift and seat.
It acts on the actual input of the transferred page at every point and
angle, before taking the subquotient of the observation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5.FrameReset

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Arena Grid Nonstandard Wire Wire.Register ValuedLattice
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates Seating
open Transport Transport.PeriodCalibration HodgeState ArchSlice.Wire.Letters Matrix
open CircleSeed DigitWindows
open scoped Grid Alphabet

variable {B : Type} {n : B → Type}
    [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R : B → ℕ → Type} {σ : BlockShape} {P : ℕ → PairedData}
    (p : ∀ i, BlockPage n R σ (P i))
    {k : ℕ → ℝ} {a : ∀ i, ThermalData (k i)} (W : ∀ i, GridW (a i) GridInputs.cap)
    {N : ℕ → Type} (g : ∀ i, N i → ∀ b (K : Region), R b K.len → ℂ → ℝ → Smooth (n b))
    (d₀ : ∀ i, N i → ∀ b (K : Region), R b K.len → GL (n b) ℤ_[2])

/-- The same change at every occurrence of a seat. -/
def central (i : ℕ) (ν : N i) (b : B) (K : Region) (q : R b K.len) (z : ℂ) (θ : ℝ) :
    Smooth (n b) :=
  placed (d₀ i ν b K q) (g i ν b K q z θ)


set_option maxHeartbeats 400000 in
/-- Use the transferred change, with the order given by the page itself. -/
theorem play_central :
    ∀ᵂ M, ∀ (i : ★ℕ) {U : Wire} {K : ★(σ.J → Region)}
      (v : ★(∀ j, SamplePages.Block n R (σ.W j) (K j)))
      (e : ★((∀ j, panel (σ.W j) (K j)) ≃+ U.X)),
      IsPage p i v e → ∀ (ν : ★(N i)), ∃ δ : Relabel U U,
        ☆(HEq δ (inputChange (d₀ i ν) (p i))) ∧ ∀ (z : ★ℂ) (θ : ★ℝ),
        δ.play (inputs (a := ☆((a i).c.fuel.A)) v e ☆(GridInputs.cap.width)
          ☆(directNotes (A := fun j => (a j).c.fuel.A) (R := fun _ => R) W (central g d₀) i ν z θ)) =
        inputs (a := ☆((a i).c.fuel.A)) v e ☆(GridInputs.cap.width)
          ☆(directNotes (A := fun j => (a j).c.fuel.A) (R := fun _ => R) W g i ν z θ) := by
  eventually M =>
  intro i U K v e page ν
  unfold IsPage at page
  unfold Relabel.play inputs
  transfer +merge [page]
  obtain ⟨rfl, eq⟩ := Sigma.mk.inj page
  have key := eq_of_heq eq
  rw [← key]
  refine ⟨inputChange (d₀ i ν) (σ := σ) (U := P i) ⟨K, v, e⟩, by rfl, fun z θ => ?_⟩
  exact inputChange_value (d₀ i ν) (σ := σ) (U := P i) ⟨K, v, e⟩ (W i)
    (fun b L q => g i ν b L q z θ)

end SectionConjecture.LogBound.SeedEstimates.M5.FrameReset
