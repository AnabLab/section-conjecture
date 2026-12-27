import SectionConjecture.LogBound.SeedEstimates.SheetSeats
import SectionConjecture.LogBound.SeedEstimates.PageFilter
import SectionConjecture.LogBound.SeedEstimates.IssuedPhases

/-!
# Read the calibrated page on the issued grid

Trcal 349–366. Transfer the ordinary page to the marked layer, on
the very occurrences used in the source. Preserve the pattern, disk,
sector, reset and target. The first half of the tolerance is for the
raw page, the second for the change of representatives.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Groups HodgeBounds Transport Grid
open DigitWindows HodgeState
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open CircleSeed OrdinaryTree LeafSeat MarkedWires
open scoped Grid Alphabet

attribute [local instance] Arena.Facts.holds

universe u

variable {V : Flags.Survey} {sch : V.Schedule} {Q : GridInputs.Input sch}
    {W : ∀ i, LocalScale (Q.engine i).arena} {N : ℕ} {vr : Grid.Rates}
    {Λ : Type u} (r : SourceRecipe Λ)
    {B : Type} [Fintype B] {I : B → FI} {n : Λ → FI} {R : B → ℕ → Type}
    (b : CentralBand) (D : FI)
    (seats : ∀ l, LeafSeat I R (fun i => b.preimage (sch.scale i)) (n l))
    {A : ℕ → Type} (g : ∀ i, A i → ∀ j (K : Region), R j K.len → ℂ → ℝ → Smooth (cols I j))
    (ℓ : ℕ → PrescribedBranch ℂ) (C' : ℕ → ℝ) (ε κ : ℝ)
    (Pt : ∀ i, (Q.engine i).arena (Band.regionWire (b.band (sch.scale i)) D).X)

local notation "pages₀" => fun i l => LeafSeat.page (seats l) i
local notation "band₀" => fun i => b.preimage (sch.scale i)

set_option maxHeartbeats 400000 in
/-- One event works for every lift, even if their number grows. The
disk and pattern are parameters here, so the comparison uses exactly
the witnesses already chosen on the raw sheet. -/
theorem page_spec_on_layer (rep : Q.Represents W) (G : GridInputs.Layer Q N vr) (he : 0 < ε) :
    ∀ᶠ i in Q.Z.U.toFilter,
      let w := sch.scale i
      let band := fun _ : ℕ => b.preimage w
      ∀ (R : B → ℕ → Type) (s : ∀ l, LeafSeat I R band (n l))
        (f : ∀ j (K : Region), R j K.len → ℂ → ℝ → Smooth (cols I j))
        (p : PrescribedBranch ℂ) (C : ℝ),
      let page := r.page (band i) (fun l => (s l).page i)
      ∀ (φ : Pattern (r.stdWire (band i) (fun l => LeafSeat.pageWire (n l) (band i))).X
          (Band.regionWire (band i) D).X)
        (y : ℂ → (Q.engine i).arena (Band.regionWire (b.band w) D).X),
      let disk := fun (U : LocalScale (Q.engine i).arena) (δ : ℝ) =>
        SpecAt GridInputs.cap.width (w ^ 2 : ℕ) (p.S true) C (δ / 32)
          (fun z α => (SamplePages.moving b w D page.blocks (φ.pre page.order)).sample
            GridInputs.cap.width (fun a K j => recenter (f a K j z α) (fun m => U (m, -m)) K))
          y (Set.range (rootAngle p))
      (∀ l θ, let a := s l
        let x := f a.block (band i) (a.grade i) (swirl (p.S true) θ) (rootAngle p θ)
        x.Regular ∧ x.B.L < N) →
      disk (W i) (ε / 2) → disk (G.sheet i) ε := by
  let := Fintype.ofFinite (r.shape (fun l => LeafSeat.shape (n l))).J
  have hd : 0 < ε / 32 - ε / 2 / 32 := by linarith
  filter_upwards [sheet_errors (I := I) r n rep G hd] with i costs
  intro w band R s f p C page φ y disk fits raw
  refine SamplePages.transfer page.blocks _ ((φ.pre page.order).post
    (SamplePages.restore b w D)) raw (sub_nonneg.mp hd.le) ?_
  intro z hz α hα
  obtain ⟨θ, rfl, rfl⟩ := circle_spin p hz hα
  have h := costs R band s
    (fun j K q => f j K q (swirl (p.S true) θ) (rootAngle p θ)) (fun l => fits l θ)
  rw [show (Q.Z.fuel i).k = ((sch.scale i ^ 2 : ℕ) : ℝ) from Q.height i] at h
  exact h

set_option maxHeartbeats 400000 in
/-- The raw page may be chosen before all the markings on the given
layer. Only its occupied grades require regularity and the weight bound. -/
theorem admits_on_layer (rep : Q.Represents W) (G : GridInputs.Layer Q N vr) (he : 0 < ε) :
    ∀ᶠ i in Q.Z.U.toFilter,
      (∀ ν l θ, let s := seats l
        let x := g i ν s.block ((band₀) i) (s.grade i) (swirl ((ℓ i).S true) θ) (rootAngle (ℓ i) θ)
        x.Regular ∧ x.B.L < N) →
      i ∈ admits r (pages₀) b sch.scale D (fun i j => W i (j, -j)) g ℓ C' (ε / 2) κ Pt →
      i ∈ admits r (pages₀) b sch.scale D (fun i j => G.sheet i (j, -j)) g ℓ C' ε κ Pt := by
  filter_upwards [page_spec_on_layer (n := n) (I := I) r b D ε rep G he]
    with i transfer fits raw
  obtain ⟨φ, y, hy, hc⟩ := raw
  let s : ∀ l, LeafSeat I R (fun _ : ℕ => (band₀) i) (n l) :=
    fun l => ⟨(seats l).block, (seats l).index, fun _ => (seats l).grade i⟩
  exact ⟨φ, y, fun ν => transfer R s (g i ν) (ℓ i) (C' i) φ y (fits ν) (hy ν), hc⟩

end SectionConjecture.LogBound.SeedEstimates.M5
