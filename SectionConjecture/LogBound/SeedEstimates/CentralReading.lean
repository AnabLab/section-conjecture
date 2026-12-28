import SectionConjecture.LogBound.SeedEstimates.IssuedRelation
import SectionConjecture.LogBound.SeedEstimates.OrderedCharts
import SectionConjecture.LogBound.SeedEstimates.PageTransport
import SectionConjecture.LogBound.ScalarCopy.Internal

/-!
# Read the original measurement on the central input

Trmark 298–318 and 372–378, trcal 114–189. Transfer the maps and
the program from the issued page. Change the coordinates of each
marked lift only once. The live input and the residue are tested in
the observed coordinates. The conclusion evaluates the issued program
directly on the central flags.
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
open Availability Matrix PadCalculus ValuedLattice ScalarCopy.Labels MarkedSystems
open scoped Grid Alphabet

universe u

variable {B : Type} {n : B → Type}
    [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {R : B → ℕ → Type} {Λ : Type u} (r : SourceRecipe Λ)
    {sh : Λ → BlockShape} {data : ℕ → Λ → PairedData}
    (pages : ∀ i l, BlockPage n R (sh l) (data i l))
    (b : CentralBand) (w : ℕ → ℕ) (D : FI)
    {k : ℕ → ℝ} {a : ∀ i, ThermalData (k i)} (W : ∀ i, GridW (a i) GridInputs.cap)
    {N : ℕ → Type} (g : ∀ i, N i → ∀ b (K : Region), R b K.len → ℂ → ℝ → Smooth (n b))
    (d₀ : ∀ i, N i → ∀ b (K : Region), R b K.len → GL (n b) ℤ_[2])
    (φ : ∀ i, DigitWindows.Pattern (r.stdWire (b.preimage (w i)) (data i)).X
      (Band.regionWire (b.preimage (w i)) D).X)
    (C : ℕ → PairedData)
    (q : ∀ i, (r.stdWire (b.preimage (w i)) (data i)).W →+ (C i).W)
    (j : ∀ i, (Band.regionWire (b.preimage (w i)) D).W →+ (C i).W)

local notation "shape₀" => r.shape sh
local notation "page₀" => fun j => r.page (b.preimage (w j)) (pages j)

local notation "gC" => FrameReset.central g d₀

set_option maxHeartbeats 400000 in
/-- At a fixed page the two finite maps are prescribed by the invoice.
At each marking, only the change of input coordinates depends on that marking.
Neither the maps nor this change depends on the point or the angle. -/
theorem central_reading :
    ∀ᵂ M, ∀ [BandRules M] [Fintype (columns D).E] [DecidableEq (columns D).E]
      (i : ★ℕ) {U : Wire} {K : ★((shape₀).J → Region)}
      (v : ★(∀ j, SamplePages.Block n R ((shape₀).W j) (K j)))
      (e : ★((∀ j, panel ((shape₀).W j) (K j)) ≃+ U.X)),
      let b₀ : ★CentralBand := ☆b
      let w₀ := ☆(w i)
      IsPage (page₀) i v e → ☆(Function.Surjective (q i)) →
      ☆(IssuedCharts.Presents (r.stdWire (b.preimage (w i)) (data i))
        (Band.regionWire (b.preimage (w i)) D) (C i) (q i) (j i) (φ i)) →
      ∃ (q₀ : Hom U ☆(C i)) (j₀ : Hom (CircleSeed.before (☆b) ☆(w i) (☆D)) ☆(C i)),
        ☆(HEq q₀ (q i)) ∧ ☆(HEq j₀ (j i)) ∧
        ∀ ν : ★(N i), ∃ (π : Relabel U U) (s : Hom U U),
          ☆(HEq π (FrameReset.inputChange (d₀ i ν) ((page₀) i))) ∧ π.Mirrors s ∧
          ∀ {L β : ★ℝ} {t : Temp} {r₀ : RegisterModel (sLog L) ☆((a i).c.fuel.A) t} {m : ℕ} {N₀ : ℕ → ℕ}
            (d : Measure L β m N₀ r₀.toValuedLattice)
            (z : ★ℂ) (θ : ★ℝ) (X : Case (columns D).E) (G : GL (columns D).E (★ℚ_[2])),
            let y := inputs (a := ☆((a i).c.fuel.A)) v e ☆(GridInputs.cap.width)
              ☆(directNotes (A := fun l => (a l).c.fuel.A) (R := fun _ => R) W g i ν z θ)
            Valid L ☆(b₀.band w₀) → X.Good L → Limited (level (sLog L) ☆(-b₀.move (w₀ ^ 2))) →
            ∀ {B' : Wire} (δ : DropSpec U B') (u : Hom (CircleSeed.before (☆b) ☆(w i) (☆D)) B'),
              (∀ x y, q₀ x = j₀ y ↔ δ.q (s x) = δ.i (u y)) →
              Live (sLog L) t y →
              pull u (residue δ (r₀.obj y)) = untwist G (d.run ☆(b₀.preimage w₀) X) →
              r₀.Rep ((show Samples ☆((a i).c.fuel.A) (CircleSeed.after (☆b) ☆(w i) (☆D)) from
                ☆(direct (A := fun l => (a l).c.fuel.A) (R := fun _ => R)
                  r pages b w D W gC i (φ i) ν)).at z θ)
                (untwist G (d.run ☆(b₀.band w₀) (X.shift ☆(-b₀.move (w₀ ^ 2))))) := by
  eventually M =>
  intro _ _ _ i U K v e b₀ w₀ page onto hp
  obtain ⟨p, q₀, j₀, stage, surj, hq, hj, _, sample⟩ :=
    ‡(issued_on_page (A := fun l => (a l).c.fuel.A) r pages b w D W gC φ C q j) i v e page onto hp
  refine ⟨q₀, j₀, hq, hj, fun ν => ?_⟩
  obtain ⟨π, hπ, play⟩ := ‡(FrameReset.play_central (page₀) W g d₀) i v e page ν
  obtain ⟨s, hs⟩ := ‡FrameReset.input_mirror π
  refine ⟨π, s, hπ, hs, ?_⟩
  intro L β t r₀ m N₀ d z θ X G y valid good low B' δ u rel live read
  obtain ⟨h, inj, left, right⟩ :=
    IssuedCharts.comparison q₀ j₀ (δ.q.comp s) (δ.i.comp u) surj (by simpa using rel)
  have hx := ‡FrameReset.input_live r₀ π s _ y hs (play z θ) live
  rw [sample ν z θ]
  refine ‡(measured_using (n := n) (R := R) (W₀ := (shape₀).W)) (r₀ := r₀)
    d v e _ (☆b) ☆(w i) p _ G valid good low q₀ j₀ stage δ s u h inj left right hx.1 ?_
  rw [hx.2]
  exact read

end SectionConjecture.LogBound.SeedEstimates.M5
