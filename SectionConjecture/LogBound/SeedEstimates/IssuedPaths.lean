import SectionConjecture.LogBound.SeedEstimates.PathCalibration
import SectionConjecture.LogBound.SeedEstimates.PricedRim
import SectionConjecture.LogBound.SeedEstimates.Restriction
import SectionConjecture.LogBound.SeedEstimates.ScriptModulus

/-!
# Calibrating the issued moving paths

Trcal 62–63 and 193–311. Restrict the wire once and use its
modulus across the replica schedule. The paid entry and the
rim tests use the same angular scale. Only the traversal and
short-step comparisons on the full wire remain geometric inputs.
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
    [OriginalSpaceLaws] [Arena.Facts] {a : ThermalData k}

local notation "bill" => v.bill L D M
local notation "H" => wireBound ι v.N J

/-- The price and the vertical allowance are those of the same
issued family, with a fixed entry bound on the integral shears.
No band needs to be selected if the family is empty. -/
def Calibration.of_issued_paths (I : a.c.fuel.SynchronizedShift a.c.fuel.A)
    (W : GridW a v.temp) (marks : HodgeState.Marks ι v.R)
    (hJ : 0 ≤ J) (ready : Ready k v.m v.p)
    {C : ℝ} {d : ℕ}
    (tests : PricedRim v.r (bill) k η G v.A (J + v.temp.width) C d)
    (paid : (bill).Paid a.c.fuel η δ)
    {r : ℝ} (rate : 0 ≤ r)
    (small : v.temp.width * (2 * H + v.temp.width) * (2 * √H * r) ≤ ((bill).e / 2) ^ 2)
    (banked : ∀ z, bank (band ι v.p z) W J ≤ (bill).e / 5 * √(Real.log k))
    (walk : ∀ z θ, Nonempty (Traversal W marks r η L D δ z (v.r z)
      ((v.r z).wet_of_room (tests.price.room z)) θ))
    (rim : ∀ z, Adapter.volume (band ι v.p z) J v.temp.width k ≠ 0 →
      let b := band ι v.p z
      letI : DecidableEq b.n := b.I.dec
      letI : Fintype b.n := b.I.fin
      let w := v.r z
      firstJets ≤ w.C ∧ ∃ A : Matrix b.n b.n ℤ,
        A.det ≠ 0 ∧ (∀ i j, (A i j).natAbs ≤ d) ∧
        w.Vertical (w.wet_of_room (tests.price.room z)) A) :
    v.Calibration a I (HodgeState.songs W marks) η G M := by
  have hk := zero_lt_one.trans tests.price.large
  -- At every actual band the maximum reduces to the issued coefficient.
  refine Calibration.of_paths v I W marks hJ ready tests.price paid
    (fun z => (v.r z).restriction) (ArchSlice.modulus _ _ _ _) rate small banked walk
    ((div_le_iff₀ hk).mp (le_max_right C (v.ℓ.S false / k))) ?_
  intro z hv
  obtain ⟨hjets, A, hdet, hsize, align⟩ := rim z hv
  refine ⟨hjets, A, d, hdet, hsize, align, ?_⟩
  rw [max_eq_left ((div_le_iff₀ hk).mpr (tests.depth z))]
  exact tests.rim z

end Moving
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
