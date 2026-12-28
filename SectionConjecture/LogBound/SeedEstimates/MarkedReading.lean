import SectionConjecture.LogBound.SeedEstimates.ReadAtRoot
import SectionConjecture.LogBound.SeedEstimates.CentralReading
import SectionConjecture.LogBound.SeedEstimates.InputMirror
import SectionConjecture.LogBound.SeedEstimates.PageMirror
import SectionConjecture.LogBound.SeedEstimates.FiniteDiagram

/-!
# The issued pattern at all angles of one measured lift

Trmark 298–318, 372–378 and trcal 114–189. Keep the page, pattern,
maps and shift supplied before measurement. The measured quotient
may depend on the lift. Its relation has to agree with the issued
one and its action on the source has to be the change on that page.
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

local notation "source₀" => fun j => r.stdWire (b.preimage (w j)) (data j)
local notation "target₀" => fun j => Band.regionWire (b.preimage (w j)) D

set_option maxHeartbeats 400000 in
/-- Apply the issued charts to the central flags at the very points
and angles on which the unplaced inputs have been measured. -/
theorem marked_reading (graph : ∀ i, FiniteDiagram ((source₀) i) ((target₀) i))
    (rel : ∀ i x y, (graph i).holds x y ↔ q i x = j i y) :
    ∀ᵂ M, ∀ [BandRules M] [Fintype (columns D).E] [DecidableEq (columns D).E]
      (i : ★ℕ) {U : Wire} {K : ★((shape₀).J → Region)}
      (v : ★(∀ j, SamplePages.Block n R ((shape₀).W j) (K j)))
      (e : ★((∀ j, panel ((shape₀).W j) (K j)) ≃+ U.X)),
      let b₀ : ★CentralBand := ☆b
      let w₀ := ☆(w i)
      IsPage (page₀) i v e → ☆(Function.Surjective (q i)) →
      ☆(IssuedCharts.Presents ((source₀) i) ((target₀) i) (C i) (q i) (j i) (φ i)) →
      ∀ (ν : ★(N i)) {L β : ★ℝ} {t : Temp} {r₀ : RegisterModel (sLog L) ☆((a i).c.fuel.A) t}
        {m : ℕ} {N₀ : ℕ → ℕ} (d : Measure L β m N₀ r₀.toValuedLattice)
        {J : Type} (z : J → ★ℂ) (θ : J → ★ℝ) (X : J → Case (columns D).E)
        (G : J → GL (columns D).E (★ℚ_[2])) (P : GL (columns D).E (★ℤ_[2])) (s : Hom U U),
        let y := fun l => inputs (a := ☆((a i).c.fuel.A)) v e ☆(GridInputs.cap.width)
          ☆(directNotes (A := fun t => (a t).c.fuel.A) (R := fun _ => R) W g i ν ⬡(z l) ⬡(θ l))
        Valid L ☆(b₀.band w₀) → (∀ l, (X l).Good L) → (∀ l, Both Limited (G l)) →
        Limited (level (sLog L) ☆(-b₀.move (w₀ ^ 2))) →
        ☆(HEq s (FrameReset.wireChange (d₀ i ν) ((page₀) i))) →
        ReadsGraph (b := r₀) d ☆(b₀.preimage w₀) s P 1
          (X := ☆((source₀) i)) (Y := ☆((target₀) i)) ☆((graph i).holds) y X G →
        ∀ l, r₀.Rep ((show Samples ☆((a i).c.fuel.A) (CircleSeed.after (☆b) ☆(w i) (☆D)) from
            ☆(direct (A := fun t => (a t).c.fuel.A) (R := fun _ => R)
              r pages b w D W gC i (φ i) ν)).at (z l) (θ l))
          (untwist (G l * dyGL P) (d.run ☆(b₀.band w₀) ((X l).shift ☆(-b₀.move (w₀ ^ 2))))) := by
  eventually M =>
  intro _ _ _ i U K v e b₀ w₀ page onto hp ν L β t r₀ m N₀ d J z θ X G P s y valid good lim low hs read
  have := ‡GraphKit.event
  obtain ⟨q₀, j₀, hq, hj, run⟩ := ‡(central_reading r pages b w D W g d₀ φ C q j) i v e page onto hp
  obtain ⟨π, s₀, hπ, mirror, deliver⟩ := run ν
  have same : U = ☆((source₀) i) := by
    unfold IsPage at page
    transfer +merge [page]
    exact (Sigma.mk.inj page).1
  have sq : s₀ = s := by
    let A : Wire := ☆((source₀) i)
    let σ : Grid.Hom A A := (show Grid.Hom ☆((source₀) i) ☆((source₀) i) from
      ☆(FrameReset.wireChange (d₀ i ν) ((page₀) i)))
    obtain ⟨δ, eq, tr⟩ : ∃ δ : Relabel A A, ☆(HEq π δ) ∧ δ.Mirrors σ := by
      unfold Relabel.Mirrors σ A
      transfer +merge [hπ]
      exact ⟨_, hπ, FrameReset.tr_wireChange ..⟩
    refine ‡SameHom.input same ?_ eq tr mirror
    unfold SameHom σ
    transfer +merge [hs]
    exact hs
  subst s₀
  obtain ⟨δ, eq, val⟩ := read.at_root (X := ☆((source₀) i)) (Y := ☆((target₀) i))
    (K := ☆(b₀.preimage w₀)) (C := ☆(C i)) ☆(q i) ☆(j i) q₀ j₀
    (by unfold SameHom; transfer +merge [hq]; exact hq)
    (by unfold SameHom b₀ w₀; transfer +merge [hj]; exact hj)
    (by transfer +merge; exact rel _) lim
  intro l
  exact deliver d (z l) (θ l) (X l) (G l * dyGL P) valid (good l) low
    δ ((show Band from ☆(b₀.preimage w₀)).pMap P.val) eq (val l).1 (val l).2

end SectionConjecture.LogBound.SeedEstimates.M5
