import SectionConjecture.LogBound.SeedEstimates.IssuedReading

/-!
# The given pattern on the transferred page

Trmark 298–318 and trwindow 92–116. On the wire of the measured page use
the pattern from the invoice, before reading the markings or the circle.
The register of its direct sample is the displayed register of that page.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows LimitStates
open CircleSeed MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard Wire Wire.Register HodgeState ArchSlice Transport.PeriodCalibration Active.Stage
open scoped Grid Alphabet

universe u

variable {B : Type} {n : B → Type}
    [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R : B → ℕ → Type} {Λ : Type u} (r : SourceRecipe Λ)
    {sh : Λ → BlockShape} {data : ℕ → Λ → PairedData}
    (pages : ∀ i l, BlockPage n R (sh l) (data i l))
    (b : CentralBand) (w : ℕ → ℕ) (D : FI)
    {A : ℕ → Arena} (W : ∀ i, ℤ → ComplexState (A i) GridInputs.cap Unit)
    {N : ℕ → Type} (g : ∀ i, N i → ∀ b (K : Region), R b K.len → ℂ → ℝ → Smooth (n b))
    (φ : ∀ i, DigitWindows.Pattern (r.stdWire (b.preimage (w i)) (data i)).X
      (Band.regionWire (b.preimage (w i)) D).X)
    (C : ℕ → PairedData)
    (q : ∀ i, (r.stdWire (b.preimage (w i)) (data i)).W →+ (C i).W)
    (j : ∀ i, (Band.regionWire (b.preimage (w i)) D).W →+ (C i).W)

local notation "shape₀" => r.shape sh
local notation "page₀" => fun j => r.page (b.preimage (w j)) (pages j)

set_option maxHeartbeats 400000 in
/-- The page determines the input wire and order. Transport the issued
pattern together with the two maps of its finite subquotient. All
three are independent of the markings, points and angles. -/
theorem issued_on_page :
    ∀ᵂ M, ∀ (i : ★ℕ) {U : Wire} {K : ★((shape₀).J → Region)}
      (v : ★(∀ j, SamplePages.Block n R ((shape₀).W j) (K j)))
      (e : ★((∀ j, panel ((shape₀).W j) (K j)) ≃+ U.X)),
      IsPage (page₀) i v e → ☆(Function.Surjective (q i)) →
      ☆(IssuedCharts.Presents (r.stdWire (b.preimage (w i)) (data i))
        (Band.regionWire (b.preimage (w i)) D) (C i) (q i) (j i) (φ i)) →
      ∃ (p : Grid.Pattern U (CircleSeed.before (☆b) ☆(w i) (☆D)))
        (q₀ : Hom U ☆(C i)) (j₀ : Hom (CircleSeed.before (☆b) ☆(w i) (☆D)) ☆(C i)),
        IssuedCharts.AtStage q₀ j₀ p ∧ q₀.Surj ∧ ☆(HEq q₀ (q i)) ∧ ☆(HEq j₀ (j i)) ∧
        ☆(HEq p (φ i)) ∧ ∀ (ν : ★(N i)) (z : ★ℂ) (θ : ★ℝ),
        (show Samples ☆(A i) (CircleSeed.after (☆b) ☆(w i) (☆D)) from
          ☆(direct (R := fun _ => R) r pages b w D W g i (φ i) ν)).at z θ =
        displayed (a := ☆(A i)) v e ☆(GridInputs.cap.width) (☆b) ☆(w i) (☆D) p
          ☆(directNotes (R := fun _ => R) W g i ν z θ) := by
  eventually M =>
  intro i U K v e page onto hp
  unfold IsPage at page
  unfold Hom.Surj IssuedCharts.AtStage Samples.at displayed
  transfer +merge [page, hp, onto]
  obtain ⟨rfl, eq⟩ := Sigma.mk.inj page
  have key := eq_of_heq eq
  dsimp only at key
  refine ⟨φ i, q i, j i, hp, onto, by rfl, by rfl, by rfl, fun ν z θ => ?_⟩
  unfold direct
  rw [← key]

end SectionConjecture.LogBound.SeedEstimates.M5
