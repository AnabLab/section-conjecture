import SectionConjecture.LogBound.SeedEstimates.MovingSlices
import SectionConjecture.LogBound.SeedEstimates.WireLoops
import SectionConjecture.LogBound.SeedEstimates.WireVertical

/-!
# Calibrating the moving family from the marked paths

Trcal 62–63 and 193–311. Use the same issued wire for both traversals
and the vertical comparison. The plan and the chosen amplitude bound
its width and volume. The lower bound on the number of jets precedes
the choice of height, band, marking and phase.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShearCalibration AnnularComparison
open HodgeState Transport.PeriodCalibration
open scoped Grid Alphabet

namespace Moving

variable {B : Type} [Fintype B] {ι : B → Type}
    [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {k η J ε G : ℝ} {M L : ℕ} {D δ : ℝ}
    (v : Moving ι k J ε)

/-- A single threshold works on all bands, including those with
different numbers of jets. -/
def firstJets : ℕ := (eventually_atTop.1 Wire.vertical).choose

omit [∀ b, DecidableEq (ι b)] in
private theorem volume_le (hk : 1 < k) (ready : Ready k v.m v.p) (z : B × Fin v.N) :
    Adapter.volume (band ι v.p z) J v.temp.width k ≤ v.A := by
  apply le_trans _ v.amplitude
  apply Real.sqrt_le_sqrt
  apply (div_le_iff₀ (Real.log_pos hk)).mpr
  let A := max (J ^ 2) ((J + v.temp.width) ^ 2)
  let b := band ι v.p z
  calc
    _ ≤ A * width (Adapter.Lo b) + A * width (Adapter.Hi b) := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left ..) (width_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right ..) (width_nonneg _))
    _ = A * width b.X := by rw [← mul_add]; exact congrArg (A * ·) b.rack.width_low_high.symm
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (wireWidth ready.one ready.plan z)
        ((sq_nonneg _).trans (le_max_left ..))

variable [OriginalSpaceLaws] [Arena.Facts] {a : ThermalData k}

local notation "bill" => v.bill L D M
local notation "H" => wireBound ι v.N J

/-- Use the tours and the rim evaluations of the actual moving
wires. The integral shear and its short-step comparison are
required only when the wire has nonzero volume. -/
def Calibration.of_paths (I : a.c.fuel.SynchronizedShift a.c.fuel.A)
    (W : GridW a v.temp) (marks : HodgeState.Marks ι v.R)
    (hJ : 0 ≤ J) (ready : Ready k v.m v.p)
    (price : Priced v.r k G M) (paid : (v.bill L D M).Paid a.c.fuel η δ)
    (restrict : ∀ z, (v.r z).RestrictionGoal)
    (modulus : ModulusGoal v.r (v.slices price restrict) a η)
    {r C : ℝ} (rate : 0 ≤ r)
    (small : v.temp.width * (2 * H + v.temp.width) * (2 * √H * r) ≤ ((bill).e / 2) ^ 2)
    (banked : ∀ z, bank (band ι v.p z) W J ≤ (bill).e / 5 * √(Real.log k))
    (walk : ∀ z θ, Nonempty (Traversal W marks r η L D δ z (v.r z)
      ((v.r z).wet_of_room (price.room z)) θ))
    (depth : v.ℓ.S false ≤ C * k)
    (rim : ∀ z, Adapter.volume (band ι v.p z) J v.temp.width k ≠ 0 →
      let b := band ι v.p z
      letI : DecidableEq b.n := b.I.dec
      letI : Fintype b.n := b.I.fin
      let w := v.r z
      firstJets ≤ w.C ∧ ∃ (A : Matrix b.n b.n ℤ) (d : ℕ),
        A.det ≠ 0 ∧ (∀ i j, (A i j).natAbs ≤ d) ∧
        w.Vertical (w.wet_of_room (price.room z)) A ∧
        allowance b.rank (Transit.glass b d) (6 * (100 * w.C)) v.A (J + v.temp.width)
          ((w.S.C.holes.card + 1 : ℝ) * (2 * C)) k η (v.ℓ.S false) ≤
            2 * (4 * (v.A + 1) * (bill).e)) :
    v.Calibration a I (HodgeState.songs W marks) η G M where
  L := L
  D := D
  δ := δ
  pos := hJ
  ready := ready
  price := price
  paid := paid
  restrict := restrict
  modulus := modulus
  loops z := ArchSlice.marked_loops (v.slices price restrict)
    ((v.r z).wet_of_room (price.room z)) hJ (le_max_left ..)
    (wireWidth ready.one ready.plan z) (banked z) rate small (walk z)
  vertical z hv := by
    obtain ⟨hjets, A, d, hdet, hsize, align, loss⟩ := rim z hv
    exact (eventually_atTop.1 Wire.vertical).choose_spec _ hjets
      (v.r z) rfl ((v.r z).wet_of_room (price.room z)) A d hdet hsize align
      (zero_lt_one.trans price.large) paid.pos.le (add_nonneg hJ v.temp.width_nonneg)
      (v.volume_le price.large ready z) le_rfl depth loss

end Moving
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
