import SectionConjecture.LogBound.SeedEstimates.Nets
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.SlotGeometry

/-!
# The actual registers of a prepared seed diagram

Identify the two-amplitude reading and fee of [M], §K3.6,
with the slot cost used in `DiagramBounds.curtain`.
-/

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT ShiftedLattice Filter VolumeComparison
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation
open scoped Alphabet Topology

variable [Digit] [OriginalSpaceLaws]
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] (ℓ : PrescribedBranch K) (σ : K →+* ℂ) {M : ℕ → Reg ℕ}
    (g : ∀ n, (counter k M n).GateEvaluation (p.inputsOf ι) (Fleet Bool K))
    (I : c.fuel.SynchronizedShift c.fuel.A)
    (song : Spin → BlockStates ι R c.fuel.A)
    (J T : ℝ)

/-- Reading in one of the actual registers with the prescribed
phase evaluation and the seed of the given block. -/
def register (z : B × Fin N) : Study I where
  X := _
  L := _
  H := _
  partition := (duetRack (ι z.1) (p.bin z).r).partition
  J := J
  J' := J + T
  mode := (fest I M).modeSafe
  action n θ := act ℓ σ g I θ n z
  seed θ := thaw I.G J (p.light ι z (song θ))

/-- The fee for this study is the term used by the compiled
verification of the whole seed diagram. -/
theorem register_fee (z : B × Fin N) (t : unitInterval) :
    (fun b θ => (register ℓ σ g I song J T z).fee b θ t) =
      slotFee ℓ σ g I song J T t z := by
  rfl

/-- Convert all finite phase comparisons to the simultaneous
input for `DiagramBounds.curtain`. The upper bound on the
length and the tolerance are common to the registers. The
individual meshes and conditional laws need not be. -/
theorem slot_costs {A ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ z : B × Fin N, Tests (register ℓ σ g I song J T z) I.season.L A ε)
    (t : unitInterval) (ht : 0 < (t : ℝ)) (z : B × Fin N) :
    Tip I.season.L (slotFee ℓ σ g I song J T t z) ((t : ℝ) * A) ε := by
  rw [← register_fee]
  have hk : 1 < c.fuel.k := lt_of_lt_of_le (by norm_num) c.large
  exact (h z).tip hk he t ht

end
end SectionConjecture.LogBound.SeedEstimates
