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
/-- The raw page may be chosen before all the markings on the given
layer. Only its occupied grades require regularity and the weight bound. -/
theorem admits_on_layer (rep : Q.Represents W) (G : GridInputs.Layer Q N vr) (he : 0 < ε) :
    ∀ᶠ i in Q.Z.U.toFilter,
      (∀ ν l θ, let s := seats l
        let x := g i ν s.block ((band₀) i) (s.grade i) (swirl ((ℓ i).S true) θ) (rootAngle (ℓ i) θ)
        x.Regular ∧ x.B.L < N) →
      i ∈ admits r (pages₀) b sch.scale D (fun i j => W i (j, -j)) g ℓ C' (ε / 2) κ Pt →
      i ∈ admits r (pages₀) b sch.scale D (fun i j => G.sheet i (j, -j)) g ℓ C' ε κ Pt := by
  let sh := fun l => LeafSeat.shape (n l)
  let := Fintype.ofFinite (r.shape sh).J
  have hd : 0 < ε / 32 - ε / 2 / 32 := by linarith
  filter_upwards [sheet_errors (I := I) r n rep G hd] with i costs fits raw
  obtain ⟨φ, y, hy, hc⟩ := raw
  refine ⟨φ, y, fun ν => ?_, hc⟩
  let page := r.page ((band₀) i) ((pages₀) i)
  refine SamplePages.transfer page.blocks _ ((φ.pre page.order).post
    (SamplePages.restore b (sch.scale i) D)) (hy ν) (sub_nonneg.mp hd.le) ?_
  intro z hz α hα
  obtain ⟨θ, rfl, rfl⟩ := circle_spin (ℓ i) hz hα
  have h := costs R (band₀) seats
    (fun j K q => g i ν j K q (swirl ((ℓ i).S true) θ) (rootAngle (ℓ i) θ))
    (fun l => fits ν l θ)
  rw [show (Q.Z.fuel i).k = ((sch.scale i ^ 2 : ℕ) : ℝ) from Q.height i] at h
  exact h

end SectionConjecture.LogBound.SeedEstimates.M5
