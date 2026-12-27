import SectionConjecture.LogBound.SeedEstimates.PageFilter

/-!
# Transfer the original page, order and output pattern together

Only the ordered input page is fixed before the world. At a stage the
internal pattern can be chosen after the common measurements. Use the
whole pattern with its wire when descending the displayed sample.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows LimitStates
open CircleSeed MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard Wire Wire.Register HodgeState ArchSlice Transport.PeriodCalibration Active Active.Stage
open scoped Grid Alphabet

universe u

variable [Tangent.Current] {B : Type} {n : B → Type}
    [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R : B → ℕ → Type} {Λ : Type u} (r : SourceRecipe Λ)
    {sh : Λ → BlockShape} {data : ℕ → Λ → PairedData}
    (pages : ∀ i l, BlockPage (fun b => n b × n b) R (sh l) (data i l))
    (b : CentralBand) (w : ℕ → ℕ) (D : FI)
    {A : ℕ → Arena} (W : ∀ i, ℤ → ComplexState (A i) GridInputs.cap Unit)
    {N : ℕ → Type} (g : ∀ i, N i → ∀ b (K : Region), R b K.len → Displaced.Grade (n b))
    (ℓ : ℕ → PrescribedBranch ℂ) (C' : ℕ → ℝ) (ε κ : ℝ)
    (Pt : ∀ i, A i (Band.regionWire (b.band (w i)) D).X)

section Sample

variable [M : World] {J : Type} [Finite J] {I : B → Type} {W₀ : J → Type}
    [∀ j, Finite (W₀ j)] {a : ★Arena} {U : Wire} {K : ★(J → Region)}
    (v : ★(∀ j, SamplePages.Block I R (W₀ j) (K j)))
    (e : ★((∀ j, panel (W₀ j) (K j)) ≃+ U.X)) (T : ★ℝ)
    (b₀ : ★CentralBand) (w₀ : ★ℕ) (D₀ : Ix) (p : Grid.Pattern U (CircleSeed.before b₀ w₀ D₀))

/-- The internal sample in the conclusion of the shifted reading. -/
def outputSample (song : ★(ℂ → ℝ → BlockStates I R a)) :
    Samples a (CircleSeed.after b₀ w₀ D₀) :=
  ☆(fun z α => (SamplePages.moving b₀ w₀ D₀ v (p.pre e)).sample T (song z α))

end Sample

omit [Tangent.Current] in
/-- The sample value is the displayed register of the very same song. -/
theorem outputSample_at {J : Type} [Finite J] {I : B → Type} {W₀ : J → Type}
    [∀ j, Finite (W₀ j)] :
    ∀ᵂ M, ∀ {a : ★Arena} {U : Wire} {K : ★(J → Region)}
      (v : ★(∀ j, SamplePages.Block I R (W₀ j) (K j)))
      (e : ★((∀ j, panel (W₀ j) (K j)) ≃+ U.X)) (T : ★ℝ)
      (b₀ : ★CentralBand) (w₀ : ★ℕ) (D₀ : Ix) (p : Grid.Pattern U (CircleSeed.before b₀ w₀ D₀))
      (song : ★(ℂ → ℝ → BlockStates I R a)) (z : ★ℂ) (α : ★ℝ) (x : ★(BlockStates I R a)),
      ☆(song z α = x) → (outputSample v e T b₀ w₀ D₀ p song).at z α =
        displayed v e T b₀ w₀ D₀ p x := by
  eventually M =>
  intro a U K v e T b₀ w₀ D₀ p song z α x hx
  unfold Samples.at outputSample displayed
  transfer +merge [hx]
  simp only [hx]

local notation "shape₀" => r.shape sh
local notation "I₀" => fun b => n b × n b
local notation "page₀" => fun j => r.page (b.preimage (w j)) (pages j)

set_option maxHeartbeats 400000 in
/-- Descend the actual pattern and the field under the original block order. -/
theorem test_issued :
    ∀ᵂ M, ∀ (i : ★ℕ) {U : Wire} {K : ★((shape₀).J → Region)}
      (v : ★(∀ j, SamplePages.Block (I₀) R ((shape₀).W j) (K j)))
      (e : ★((∀ j, panel ((shape₀).W j) (K j)) ≃+ U.X))
      (p : Grid.Pattern U (CircleSeed.before (☆b) ☆(w i) (☆D)))
      (y : Wire.Field ☆(A i) (CircleSeed.after (☆b) ☆(w i) (☆D))),
      IsPage (page₀) i v e →
      (∀ ν : ★(N i), IsSpec ☆(GridInputs.cap.width) ☆((w i ^ 2 : ℕ) : ℝ)
        ☆((ℓ i).S true) ☆(C' i) ☆(ε / 32)
        (outputSample (a := ☆(A i)) v e ☆(GridInputs.cap.width) (☆b) ☆(w i) (☆D) p
          ☆(directNotes (R := fun _ => R) W g i ν))
        y ☆(Set.range (rootAngle (ℓ i)))) →
      rd (y 0) ☆(Pt i) ≤ ☆(κ * √(Real.log (w i ^ 2 : ℕ))) →
      test (admits r pages b w D W g ℓ C' ε κ Pt) i := by
  eventually M =>
  intro i U K v e p y hp hs hc
  unfold IsPage at hp
  unfold IsSpec outputSample at hs
  unfold test
  transfer +merge [hp, hs, hc]
  obtain ⟨rfl, he⟩ := Sigma.mk.inj hp
  have key := eq_of_heq he
  dsimp only at key
  refine ⟨p, y, fun ν => ?_, hc⟩
  unfold direct
  rw [← key]
  exact hs ν

end SectionConjecture.LogBound.SeedEstimates.M5
